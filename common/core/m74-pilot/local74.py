"""Produce exact Schur directions for a coefficient-domain additive layer."""
import ctypes,math
import numpy as np
from types import SimpleNamespace
from time import perf_counter
from kernel_adapter import kernels
from kernels import build_cpp,arr,integer,word,ensure_primes,residues
from forward129 import check

class Local:
    def __init__(self,ev,root):
        self.ev=ev; m=ev.A.m
        self.tables=[]
        self.lib=lib=ctypes.CDLL('./compound74.so')
        lib.compound_prepare.argtypes=[integer,word,word,integer,ctypes.c_void_p,arr]
        lib.compound_lines.argtypes=[integer,word,word,integer,arr,arr,arr,integer,integer]
        lib.compound_join.argtypes=[integer,word,arr,arr,integer,integer]
        self.diag=None
        if ev.cfg.get('flat'):
            diag=np.load(root/'F4.npy',allow_pickle=False)
            check(diag.shape==(2,ev.A.n) and diag.dtype==np.int64,'public boundary')
            self.diag=diag.astype(object)
        for i in range(3 if self.diag is not None else 2):
            v=np.load(root/f'F{i+1}-matrix.npy',allow_pickle=False)
            check(v.shape==(2,(1,3,3)[i],2,m,m) and v.dtype==np.int64,'coefficient map')
            self.tables.append(np.ascontiguousarray(v))
        self.entry=self.project=None
        if ev.cfg.get('coefficient_return'):
            self.entry=np.load(root/'B0.npy',allow_pickle=False)
            self.project=np.load(root/'B4.npy',allow_pickle=False)
            check(self.entry.shape==(2,ev.A.n) and self.project.shape==(1,ev.A.n) and
                  self.entry.dtype==self.project.dtype==np.int64,'backward boundary shape')
            self.entry=self.entry.astype(object);self.project=self.project.astype(object)
            check(len(self.tables)==3,'coefficient layout')
            for i in range(3):
                b=np.load(root/f'B{i+1}-matrix.npy',allow_pickle=False)
                check(b.shape==((2,2,1)[i],(2,4,4)[i],2,m,m) and b.dtype==np.int64,'backward matrix')
                self.tables.append(np.ascontiguousarray(b))
        self.sizes=[np.max(abs(v),axis=(-1,-2)).astype(object) for v in self.tables]
        self.basis_bound=int(ev.A.coefficient_bound//(36*ev.A.schur.coefficient_bound))
        check(self.basis_bound>0,'Kostka bound')
    def memory(self):return sum(a.nbytes for a in self.tables)+sum(d.size*8 for d in [self.diag,self.entry,self.project] if d is not None)
    def enable_direct(self):
        lib=self.directlib=build_cpp(kernels/'direct.cpp',flags=('-march=native',))
        lib.rs_apply_direct.argtypes=[integer,integer,word,ctypes.c_void_p,arr,arr,integer,integer]
        lib.rs_join_direct.argtypes=[integer,word,arr,arr]
        lib.rs_first_direct.argtypes=lib.rs_apply_direct.argtypes
        lib.rs_accumulate_first.argtypes=[integer,word,word,arr,arr]
    def extra_bound(self,levels,modulus):
        # The c0 direct terms and all c1 digits recombined in Z are bounded
        # by the same centered limb bound after exact linear reassembly.
        peak=max(int(u.sum()) for i in levels for u in self.sizes[i])
        return 3*self.ev.A.m*6*(modulus//2)*peak*int(self.ev.ks_special_prime)
    def first_direct(self,engine,stage,inputs,level,ps,info,proj=None):
        t=perf_counter();ev=self.ev;op=engine.wordops;m=ev.A.m;lib=self.directlib
        mat=self.tables[stage];no,ni=mat.shape[:2];nt=len(ps);B=m*(m-1)//2
        check(len(inputs)==ni and 1<=no<=2 and 1<=ni<=4,'direct first shape')
        cap=int(engine.cfg['q'])//2 if stage==0 else level//2
        if stage<3:check(proj is getattr(engine.composed,'projection',None),'direct projection match')
        x=proj.direct(inputs[:,0]) if proj else op.linear([(1,inputs[:,0])],12*cap+1)
        op.basis(x,True)
        src=op.rns(x,ps)
        lines=np.empty((nt,no,B,m),np.uint64)
        size=min(B,max(1,math.ceil(ev.threads/(no*nt))))
        def apply(t0):
            h,k=divmod(t0,size);a,j=divmod(h,no)
            rc=lib.rs_first_direct(m,ni,ps[a],mat[j].ctypes.data,src[a],lines[a,j],B*k//size,B*(k+1)//size)
            check(not rc,'direct first')
        ev.parallel(apply,nt*no*size)
        info.update(direct_primes=nt,direct_s=perf_counter()-t)
        return lines
    def main_direct(self,engine,stage,inputs,stat,all_inputs=False,level=None):
        t=perf_counter();ev=self.ev;A=ev.A;lib=self.directlib
        m=A.m;N=A.n;B=m*(m-1)//2
        ni=len(inputs) if all_inputs else 2
        mat=np.ascontiguousarray(self.tables[stage][:,:ni]);no=len(mat)
        check(0<=stage<=5 and 1<=no<=2 and 1<=ni<=4 and mat.shape[1]==ni,'direct input')
        M=level if level is not None else inputs[0].modulus
        as_words=isinstance(inputs,np.ndarray)
        if as_words:
            op=engine.wordops
            cap=int(engine.cfg['q'])//2 if stage==0 else M//2
            x=op.linear([(1,inputs)],12*cap+1)
            op.basis(x,True)
            peak=6*cap
        else:
            x=ev.schur(np.array([r for k in range(ni) for r in (inputs[k].c0,inputs[k].c1)],object))
            peak=max(map(abs,x.flat))
        bound=3*m*peak*max(int(row.sum()) for row in self.sizes[stage][:,:ni])
        ps=ensure_primes(A,max(1,bound));nt=len(ps)
        src=op.rns(x,ps) if as_words else residues(x,ps)
        size=min(B,max(1,math.ceil(ev.threads/(no*nt))))
        z=np.empty((nt,no,2,N),np.uint64)
        lines=np.empty((nt,no,B,m,2),np.uint64)
        def apply(task):
            h,j=divmod(task,size);a,c=divmod(h,no)
            rc=lib.rs_apply_direct(m,ni,ps[a],mat[c].ctypes.data,src[a],lines[a,c],B*j//size,B*(j+1)//size)
            check(not rc,'direct contraction')
        def join(task):
            a,c=divmod(task,no)
            check(not lib.rs_join_direct(m,ps[a],lines[a,c],z[a,c]),'direct gather')
        ev.parallel(apply,nt*no*size)
        ev.parallel(join,nt*no)
        if as_words:v=op.recover(z,ps,bound,M)
        else:v=A.from_schur(engine.reconstruct(z.reshape(nt,-1),ps,bound,M).reshape(2*no,N)).reshape(no,2,N)
        stat.update(direct_primes=nt,direct_s=perf_counter()-t)
        return v
    def trace(self,engine,stage,inputs,stat,bypass_only=False,tail=False):
        ev=self.ev;A=ev.A;lib=self.lib;N=A.n;m=A.m;B=m*(m-1)//2
        t=perf_counter()
        mat=self.tables[stage];no,ni=mat.shape[:2];L=m-3;d=3*L
        if tail:
            check(not bypass_only and stage in (1,2) and ni==3,'skip tail')
            mat=np.ascontiguousarray(mat[:,2:]);inputs={0:inputs[2]};ni=1
        check(sorted(inputs)==list(range(ni)) and d==ev.B.d,'coefficient input')
        M=inputs[0].modulus
        check(all(c.modulus==M for c in inputs.values()),'coefficient level')
        x=ev.schur(np.array([r for k in range(ni) for r in (inputs[k].c0,inputs[k].c1)],object))
        sizes=[max(map(abs,r)) for r in x]
        # C^a (a<=2) has maximum row sum 3. C^b (b<=m-4) has
        # maximum column sum 3. D has three contributions of width m.
        diag_bound=bound=1
        for o in range(no):
            b0=b1=b2=0
            for j in range(ni):
                off,diag=map(int,self.sizes[stage][o,2 if tail else j])
                b0+=(off+diag)*int(sizes[2*j])
                b1+=diag*int(sizes[2*j+1])
                if not bypass_only or j>=2:b2+=9*off*int(sizes[2*j+1])
            diag_bound=max(diag_bound,3*m*max(b0,b1))
            bound=max(bound,3*m*b2*self.basis_bound)
        if not bypass_only:bound=max(bound,diag_bound)
        ps=ensure_primes(engine.A148,max(bound,diag_bound));nt=len(ps);P=nt*no
        src=residues(x,ps)
        stat['trace_prepare_s']=perf_counter()-t
        t=perf_counter();tab=np.empty((P,ni,m,4*m),np.uint64)
        def prepare(j):
            a,o=divmod(j,no);w=engine.A148.schur.kernels[a].omega
            check(not lib.compound_prepare(m,ps[a],w,ni,mat[o].ctypes.data,tab[j]),'compound prep')
        ev.parallel(prepare,P)
        if bypass_only:
            check(ni==3 and stage in (1,2),'moment bypass')
            # The two direct matrices are left untouched. Zero only the two
            # correlation spectra already covered by the composed key.
            tab[:,:2].reshape(P,2,-1)[:,:,2*m*m:]=0
        stat['trace_public_s']=perf_counter()-t
        t=perf_counter()
        size=max(1,min(B,math.ceil(ev.threads/P)*2))
        lines=np.empty((P,B*m,L+2),np.uint64)
        moments=np.empty((P,d+2,N),np.uint64)
        def work(task):
            j,h=divmod(task,size);a=j//no;w=engine.A148.schur.kernels[a].omega
            check(not lib.compound_lines(m,ps[a],w,ni,tab[j],src[a],lines[j],B*h//size,B*(h+1)//size),'compound lines')
        def join(task):
            j,h=divmod(task,size);a=j//no
            check(not lib.compound_join(m,ps[a],lines[j],moments[j],N*h//size,N*(h+1)//size),'compound gather')
        ev.parallel(work,P*size)
        t1=perf_counter()
        ev.parallel(join,P*size)
        stat.update(trace_kernel_s=perf_counter()-t,correlations_s=t1-t,join_s=perf_counter()-t1,
             outputs=no,trace_primes=nt,weight_blocks=ni*no,method='commutator-v1',integer_bound_bits=bound.bit_length())
        moments=moments.reshape(nt,no,d+2,N)
        del lines
        t=perf_counter()
        direct=np.ascontiguousarray(moments[:,:,[0,d+1],:]).reshape(nt,2*no*N)
        z=A.from_schur(engine.reconstruct(direct,ps,diag_bound,M).reshape(2*no,N)).reshape(no,2,N)
        stat['trace_reconstruct_s']=perf_counter()-t
        if bypass_only:
            ps=ensure_primes(engine.A148,bound)
            moments=moments[:len(ps)]
        return SimpleNamespace(moments=moments,M=M,z=z,ps=ps,bound=bound,direct_bound=diag_bound*self.basis_bound)

    def boundary(self,engine,out,D,stat):
        import run_distributed_bootstrap as runner
        ev=self.ev;A=ev.A;M=out[0].modulus
        check(M==out[1].modulus and M%D==0,'boundary moduli')
        t=perf_counter()
        z=np.empty((2,2,A.n),dtype=object)
        for i,x in out.items():
            for j,y in enumerate((x.c0,x.c1)):z[i,j]=A.multiply(y,self.diag[i],M)
        result={}
        for j in (0,1):
            a,b=A.normalize(z[1]+(1-2*j)*z[0],M)
            result[j]=ev.rescale(runner.Cipher(a,b,M),D)
        stat.update(diagonal_s=perf_counter()-t,diagonal_components=4)
        return result
