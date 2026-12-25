"""Schur-residue EvalMod. A single remainder determines the rounding,
even if many more limbs of the ciphertext are being retained.
"""
import ctypes as ct
from time import perf_counter
import numpy as np
import math
from words import Pair,extent,Numerator
from forward129 import check

class Retry(Exception):
    """Discard partial phase and retry the original guarded evaluator."""

class Flow:
    def __init__(self,op):
        self.op=op
        check(op.joined is not None and op.merge_scale and op.tree is not None and
              op.spec.mode=='complex' and op.native_split is not None,'RNS flow prerequisites')
        self.ps=[op.native_map[m] for m in op.M[:-1]]
        self.shape=(2,2,op.N)
        self.period=2*op.N
        self.L=op.lib
        i,p,s=ct.c_int,ct.c_void_p,ct.c_char_p
        self.L.rs_affine_residues.argtypes=[i]*4+[p]*4
        self.L.rs_center_guard.argtypes=[i]*3+[p]*2+[s]*2
        self.memo={}
    def enter(self,a):
        op=self.op
        v=op.linear([(1,a.data)],12*op.M[0]+1)
        op.basis(v,True)
        return Pair(op.rns(v,self.ps[0]),0)
    def affine(self,terms,ps,c=0,divisor=1,post=(),post_c=0):
        # (sum terms + c)/divisor + (sum post + post_c) over each field.
        # Every array begins with the supplied primes, in the same order.
        arrays=[a for _,a in (*terms,*post)]
        dst=np.empty((len(ps),)+self.shape,np.uint64)
        nt=len(ps)
        check(1<=len(arrays)<=16 and all(a.shape[1:]==self.shape and
             a.shape[0]>=nt and a.flags.c_contiguous and a.dtype==np.uint64 for a in arrays),'residue layout')
        factors=[]
        for p in ps:
            inv=pow(int(divisor),-1,p)
            factors.append([int(v)*inv%p for v,_ in terms]+[int(v)%p for v,_ in post]+[(int(c)*inv+int(post_c))%p])
        v=np.asarray(factors,np.uint64);m=np.asarray(ps,np.uint64)
        data=(ct.c_void_p*len(arrays))(*(a.ctypes.data for a in arrays))
        rc=self.L.rs_affine_residues(math.prod(self.shape),nt,self.period,len(arrays),data,
                 dst.ctypes.data,m.ctypes.data,v.ctypes.data)
        check(not rc,'residue linear map %d'%rc)
        return dst
    def remainder(self,v,ps,b):
        op=self.op
        d=math.prod(ps)
        # Only the dropped moduli are needed. The inverse integer basis
        # must precede centering: monomial and Schur rounding differ.
        a=op.recover(v,ps,d//2,d)
        r=np.empty(self.shape+(extent(12*d+1),),np.uint64)
        rc=self.L.rs_center_guard(math.prod(self.shape),r.shape[-1],a.shape[-1],
                     a.ctypes.data,r.ctypes.data,str(d).encode(),str(b).encode())
        if rc==8:raise Retry
        check(not rc,'centered remainder %d'%rc)
        op.basis(r,True)
        return r
    def drop(self,terms,ps,nxt,c=0,b=0,post=(),post_c=0):
        h=len(nxt)
        check(0<h<len(ps) and nxt==ps[:h],'nested residue levels')
        tail=ps[h:]
        d=math.prod(tail)
        op=self.op
        op.stats['remainder_limbs']+=len(tail)
        op.stats['kept_limbs']+=h
        if len(terms)==1 and terms[0][0]==1 and c==0:
            v=terms[0][1][h:len(ps)]
        else:v=self.affine([(f,a[h:]) for f,a in terms],tail,c)
        r=self.remainder(v,tail,b)
        residual=op.rns(r,nxt)
        return self.affine(terms+[(-1,residual)],nxt,c,d,post,post_c)
    def product_drop(self,z,item,l,post,post_sign,post_c):
        if isinstance(post,Numerator):
            check(post.l==l+1 and len(post.terms)<16,'merged term layout')
            ps=self.ps[l]
            d=post_sign*item.mult
            # On all extra primes the low contribution is identically zero.
            terms=[(1,z)]+[(f*d,a) for f,a in post.terms]
            z[:len(ps)]=self.affine(terms,ps,post.c*d)
            post=None
            self.op.stats['merged_numerators']+=1
        add=[] if post is None else [(post_sign,self.mov(post,l+1).data)]
        return self.drop([(1,z)],item.ps,self.ps[l+1],b=item.b,post=add,post_c=post_c)
    def mov(self,a,l):
        op=self.op;i=a.l
        check(i<=l<len(self.ps),'flow move')
        if i==l:return a
        if (a,l) in self.memo:
            op.stats['moves_reused']+=1
            return self.memo[a,l]
        v=self.drop([(op.adjust[i,l],a.data)],self.ps[i],self.ps[l])
        y=Pair(v,l)
        if op.moved is not None:self.memo[a,l]=y
        return y
    def linear(self,terms,c,l,j):
        return Pair(self.drop(terms,self.ps[l],self.ps[j],c),j)
    def raw(self,terms,l,tmp):
        op=self.op;ps=self.ps[l];m=op.M[l]
        mode=int(all(x is y for x,y in terms))
        data=[x.data for row in terms for x in (row[:1] if mode else row)]
        lanes=self.shape[0]
        check(0<len(terms)<=8 and all(v.shape==(len(ps),)+self.shape for v in data),'flow multiplication')
        op.stats['native_products']+=1
        op.stats['raw_crt_rows']+=len(ps)
        op.stats['raw_forward_count']+=len(ps)*len(data)*2*lanes
        op.stats['direct_inverse_saved']+=len(ps)*lanes*2
        op.stats['dot_terms']+=lanes*len(terms)
        op.stats['dot_squares']+=lanes*len(terms)*mode

        z=np.empty((len(ps),lanes,op.N),np.uint64)
        if hasattr(op,'bank'):
            ix=np.arange(2*len(data),dtype=np.int32)
            op.bank.run(data,ps,[(ix,len(terms),mode,0)],z,tmp)
        else:
            rv=data[0] if len(data)==1 else np.concatenate(data,axis=2)
            op.native_split.raw(rv,ps,len(terms),mode,z,tmp,mono=0)
        if getattr(op,'direct_split',False):return z
        return op.recover(z,ps,m//2,m)
    def mul(self,terms,pair=False,twice=False,negative=False,post=None,post_sign=1,post_c=0,weight=None):
        op=self.op
        check(not pair,'RNS flow complex pairs')
        if op.profile:t=perf_counter()
        l=max(x.l for row in terms for x in row)
        m,n,K=op.M[l],op.M[l+1],op.L[l]
        terms=[(self.mov(x,l),self.mov(y,l)) if x is not y else (lambda a:(a,a))(self.mov(x,l)) for x,y in terms]
        factor=(-1 if negative else 1)*(2 if twice else 1)
        if weight is not None:
            check(not twice and not negative and 0<abs(weight)<=1<<24,'basis product weight')
            factor=weight
        h=op.joined.hold(self.shape[0],K)
        item=op.joined.plans[K]
        if getattr(op,'direct_split',False):
            from split_rns import digits
            u=digits(op,self.raw(terms,l,h),l,factor)
        else:u=op.linear([(factor,self.raw(terms,l,h))],K,num=K,den=m)
        if op.profile:t1=perf_counter()
        z=op.switch(u,K,join=(h,factor*item.mult),residue_out=True)
        del h,u
        if op.profile:t2=perf_counter()
        if l+1<len(self.ps):
            y=self.product_drop(z,item,l,post,post_sign,post_c)
        else:
            check(post is None and not post_c,'last doubling')
            # The terminal modulus is not nested. Recover it as in joint.py.
            y=op.joined.round(op.recover(z,item.ps,item.T//2,item.T),K)
            if y is None:raise Retry
        op.stats['projection_pass']+=1
        if op.profile:op.product_info.append([l,round(t1-t,5),round(t2-t1,5),round(perf_counter()-t2,5)])
        return Pair(y,l+1)

    def batch(self,jobs,l):
        op=self.op
        if len(jobs)==1:
            terms,negative,post,sign,c=jobs[0]
            return [self.mul(terms,negative=negative,post=post,post_sign=sign,post_c=c)]
        if op.profile:t=perf_counter()
        m,K=op.M[l],op.L[l]
        ps=self.ps[l];nt=len(ps)
        item=op.joined.plans[K]
        g=len(jobs);lanes=g*2
        bank={};index=[];prior=0
        for terms,negative,post,sign,c in jobs:
            check((post is None or post.l==l+1) and 1<=len(terms)<=8,'group output')
            mode=int(all(x is y for x,y in terms))
            order=[]
            for row in terms:
                for x in (row[:1] if mode else row):
                    k=bank.setdefault(x,len(bank))
                    order.extend((2*k,2*k+1))
                    prior+=1
            index.append((np.array(order,np.int32),len(terms),mode,int(negative)))
            op.stats['dot_terms']+=2*len(terms)
            op.stats['dot_squares']+=2*len(terms)*mode
        op.stats['native_products']+=g
        op.stats['raw_crt_rows']+=nt*g
        op.stats['raw_forward_count']+=nt*4*len(bank)
        op.stats['group_saved_forwards']+=nt*4*(prior-len(bank))
        op.stats['direct_inverse_saved']+=nt*lanes*2
        op.stats['grouped_calls']+=1

        z=np.empty((nt,lanes,op.N),np.uint64)
        h=op.joined.hold(lanes,K)
        if hasattr(op,'bank'):
            op.bank.run([x.data for x in bank],ps,index,z,h)
        else:
            rv=np.concatenate([x.data for x in bank],axis=2)
            op.native_split.raw_group(rv,ps,index,z,h)
            del rv
        if getattr(op,'direct_split',False):
            from split_rns import digits
            u=digits(op,z,l,1)
        else:u=op.linear([(1,op.recover(z,ps,m//2,m))],K,num=K,den=m)
        del z
        if op.profile:t1=perf_counter()
        out=op.switch(u,K,join=(h,item.mult),residue_out=True)
        del h,u
        if op.profile:t2=perf_counter()
        results=[]
        for i,(_,_,post,sign,c) in enumerate(jobs):
            v=out[:,2*i:2*i+2]
            if not getattr(self,'stride_ok',False):v=np.ascontiguousarray(v)
            y=self.product_drop(v,item,l,post,sign,c)
            results.append(Pair(y,l+1))
        op.stats['projection_pass']+=g
        if op.profile:op.product_info.append([l,round(t1-t,5),round(t2-t1,5),round(perf_counter()-t2,5)])
        return results
