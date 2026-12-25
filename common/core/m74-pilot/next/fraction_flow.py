"""Fused, checked RNS drop for the Schur wire format. Falls back to exact CRT."""
import ctypes as ct
import math,numpy as np,os
from residue_flow import Flow as IntegerFlow
from forward129 import check
N=64824
B=1<<58
R=1<<64
class Flow(IntegerFlow):
    def __init__(self,op):
        super().__init__(op)
        self.lib=ct.CDLL('next/quotient.so')
        self.lib.quotient.argtypes=[ct.c_int]*5+[ct.c_void_p]*3+[ct.c_uint64]+[ct.c_void_p]*5
        assert self.lib.start()==214
        assert self.shape==(2,2,N) and op.convert.row_sum==8436
        self.scratch=(np.empty((16,4*N),np.uint64),np.empty(4*N,np.int64),
              np.zeros((4,N+1),np.int64),np.empty(4*N,np.int8))
        self.threads=int(os.getenv('RS_TEAM','48'))
        self.checks=os.getenv('RS_QUOTIENT_CHECK')=='1'
        self.memo_q={}
    def drop(self,terms,ps,nxt,c=0,b=0,post=(),post_c=0):
        h=len(nxt);tail=ps[h:];s=len(tail);n=len(terms);t=len(post)
        assert list(nxt)==list(ps[:h]) and h and 1<=s<=16 and 1<=n and n+t+s<=32
        assert len(set(map(int,ps)))==h+s
        d=math.prod(tail);b=int(b)
        assert 0<=b<d
        margin=(b*(B//2)+d-1)//d + 2*s*self.op.convert.row_sum
        if margin>=B//2:return super().drop(terms,ps,nxt,c,b,post,post_c)
        arr=[x for _,x in (*terms,*post)]
        assert all(x.flags.c_contiguous and x.dtype==np.uint64 and x.shape[1:]==self.shape and
           x.shape[0]>=(len(ps) if i<n else h) for i,x in enumerate(arr))
        ptrs=(ct.c_void_p*len(arr))(*(x.ctypes.data for x in arr))
        mods=np.array(ps,np.uint64);c=int(c);post_c=int(post_c)
        drivers=np.zeros((len(ps),1+n+t+s),np.uint64)
        for j,p in enumerate(ps):
            p=int(p)
            if j<h:
                inv=pow(d,-1,p)
                drivers[j,0]=(c*inv+post_c)%p
                drivers[j,1:1+n]=[int(f)*inv*R%p for f,_ in terms]
                drivers[j,1+n:1+n+t]=[int(f)*R%p for f,_ in post]
                drivers[j,1+n+t:]=[-pow(q,-1,p)*R%p for q in tail]
            else:
                inv=pow(d//p,-1,p)
                drivers[j,0]=c*inv%p
                drivers[j,1:1+n]=[int(f)*inv*R%p for f,_ in terms]
        out=np.empty((h,)+self.shape,np.uint64)
        rc=self.lib.quotient(h,s,n,t,self.threads,ptrs,mods.ctypes.data,drivers.ctypes.data,
            margin,*(x.ctypes.data for x in self.scratch),out.ctypes.data)
        if rc==8:
            self.op.stats['fractional_fallbacks']+=1
            return super().drop(terms,ps,nxt,c,b,post,post_c)
        check(not rc,'fractional quotient')
        if self.checks:
            ref=super().drop(terms,ps,nxt,c,b,post,post_c)
            if not np.array_equal(ref,out):
                j=tuple(k[0] for k in np.where(ref!=out))
                raise ValueError(('residue quotient difference',j,int(np.count_nonzero(ref!=out))))
        else:
            self.op.stats['remainder_limbs']+=s
            self.op.stats['kept_limbs']+=h
        self.op.stats['fractional_verified']+=4*N
        return out
