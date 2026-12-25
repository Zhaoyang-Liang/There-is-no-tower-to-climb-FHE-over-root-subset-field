"""Certified forward tables with one temporary auxiliary prime.
Only public, already generated key rows are converted. Approximation
is never accepted on an ambiguous rounding boundary.
"""
import math
import numpy as np
from kernels import ensure_primes
from forward129 import check
from relins import round_guard

def divup(a,b):return (a+b-1)//b
def nearest(a,b):return (a+b//2)//b

class Projection:
    def __init__(self,comp,guard,mat,alt,diag):
        from fused import library
        e=comp.engine;op=e.wordops
        self.wire=getattr(e.opt,'wire_dot',False)
        check(8<=guard<=60 and e.unified and comp.merge and comp.split and
              e.opt.word_chain and e.opt.word_crt and comp.factor==[1]*3,'forward projection interface')
        m=op.A.m;Q=comp.Q;P=e.ev.ks_special_prime
        self.Q=Q;self.W=Q*P;self.op=op
        self.g=comp.gadget
        self.exactlib=library(False,0)
        if comp.style>=6:
            from paired_table import PAIRS48
            check(m==64 and self.Q>1 and comp.lift3,'48-bit forward configuration')
            pool,ws=map(list,zip(*PAIRS48))
            check(all(2**47<p<2**48 and pow(w,64,p)==p-1 for p,w in PAIRS48),'public roots')
        else:
            pool=ensure_primes(op.A,1<<1510)
            ws=[op.A.schur.kernels[j].omega for j in range(len(pool))]
        self.u=u=pool[0];self.omega=ws[0]
        def peak(a,b):
            # Twice the maximum error per coefficient, in units of the
            # output T. Include the separately compiled c1 diagonal.
            amp=4*m*3*3*(m-3)*int(abs(a).max())+int(abs(b).max())
            return 1+divup(amp,u)
        main=peak(mat,diag[2])
        skip=max(peak(a,diag[i]) for i,a in zip([0,comp.depth+2],alt))
        # Bound each real component before combining the two channels.
        row=3*16*m**3*6
        direct=max(3*m*6*max(int(arr.sum()) for arr in e.coeff.sizes[j]) for j in range(3))
        inner=2*((comp.depth-1)*(self.g//2)+comp.fulltop)*main
        self.b=b=op.convert.row_sum*(row*(inner+2*comp.skip_peak*skip)+direct)
        self.lift=comp.lift3
        self.early=b
        target=Q*b
        if self.lift:
            E=int(e.cfg['linear_weight_scales']['forward'][0])
            check(E>1 and Q%E==0,'forward lift ratio')
            self.early=op.convert.row_sum*(row*(int(e.cfg['q'])//2)*main+direct)
            target=max(Q*self.early,(Q//E)*b)
        T=1;ps=[];roots=[]
        for j,p in enumerate(pool[1:],1):
            if T>=target<<guard:break
            ps.append(p);T*=p;roots.append(ws[j])
        check(T>=target<<guard and len(ps)<=28 and all(u>p//2 and u<2*p for p in ps),'projected front extent')
        self.T=T;self.S=T*u;self.ps=ps;self.roots=roots
        self.meta=dict(primes=len(ps),main_error_units=main,skip_error_units=skip,
           guard=guard,guard_actual=math.log2(T/target),error_bound=b,extra_prime=u,
           first_error_bound=self.early,front_lift=self.lift,skip_peak=comp.skip_peak,
           product_bits=T.bit_length(),direct=direct,basis_row_sum=op.convert.row_sum)

    def keys(self,data,n,width):
        # Batch the conversion of the unsigned wire rows. One extra word
        # avoids giving a sign bit to any high byte in the packed input.
        count=len(data)*n
        if self.wire:
            import ctypes as ct
            primes=np.asarray(self.ps+[self.u],np.uint64)
            check(all(a.dtype==np.uint8 and a.nbytes==n*width and a.flags.c_contiguous for a in data),'wire input')
            pointers=(ct.c_void_p*len(data))(*(a.ctypes.data for a in data))
            out=np.empty((len(primes),count),np.uint64)
            slow=ct.c_uint64(0)
            f=self.op.lib.rs_project_wire
            f.argtypes=[ct.c_int]*4+[ct.c_void_p]*3+[ct.c_char_p,ct.POINTER(ct.c_uint64)]
            rc=f(len(data),n,width,len(primes),pointers,out.ctypes.data,primes.ctypes.data,
                 str(self.W).encode(),ct.byref(slow))
            check(rc==0,'wire projection %d'%rc)
            self.meta['wire_checked']=self.meta.get('wire_checked',0)+count
            self.meta['wire_fallbacks']=self.meta.get('wire_fallbacks',0)+slow.value
            return out
        a=np.zeros((count,8*(width//8+1)),np.uint8)
        for j,v in enumerate(data):a[j*n:(j+1)*n,:width]=v.reshape(n,width)
        h=self.op.linear([(1,a.view(np.uint64))],self.S,num=self.S,den=self.W)
        del a
        return self.op.rns(h,self.ps+[self.u])

    def weights(self,rows,matrices,diag,k,targets):
        ev=self.op.ev;m=self.op.A.m
        lib=self.exactlib;ps=self.ps;nt=len(ps)
        pad=targets.shape[-2]
        h=nearest(self.S*int(self.g)**k,self.Q)
        rem=np.empty((len(matrices),)+targets.shape[2:],np.uint64)
        def one(i,j,c,p,root,target):
            idx,mat=matrices[i]
            rc=lib.fc_weights(m,p,root,mat.ctypes.data,rows[j],c,0,pad//8,target)
            check(not rc,'weight lift')
            if c:
                rc=lib.fc_diagonal(m,p,root,diag[idx].ctypes.data,h%p,target)
                check(not rc,'weight diagonal')
        def lift(x):
            i,c=divmod(x,2)
            one(i,nt,c,self.u,self.omega,rem[i])
        ev.parallel(lift,2*len(matrices))
        def reduce(x):
            t,c=divmod(x,2);i,j=divmod(t,nt)
            p=ps[j];root=self.roots[j];v=targets[matrices[i][0],j]
            one(i,j,c,p,root,v)
            check(not lib.fc_drop_pair(m,p,root,self.u,c,rem[i],v),'divide and split')
        ev.parallel(reduce,2*nt*len(matrices))

    def direct(self,values):
        # Center only after changing to the public T/Q scale. Leave
        # headroom for the integer basis expansion immediately following.
        return self.op.linear([(1,values)],12*self.T+1,num=self.T,den=self.Q)

    def finish(self,values,M,drop):
        check(self.Q%M==0 and M%drop==0,'output divisor')
        b=self.b
        if self.lift:
            check(M==self.Q,'all projected inputs at top level')
            if drop==1:b=self.early
        a=round_guard(self.op,values,self.Q//drop,self.T,b)
        # The first implementation fails closed. No unverified output is
        # returned if any coordinate cannot be certified.
        check(a is not None,'ambiguous public table rounding')
        if self.Q!=M:a=self.op.linear([(1,a)],M//drop)
        return a

