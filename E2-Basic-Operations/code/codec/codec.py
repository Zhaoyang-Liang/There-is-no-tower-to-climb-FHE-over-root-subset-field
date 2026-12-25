"""Group III plaintext codec. Same tensor, roots, scale and slot order as CapacityEmbedding."""
import ctypes as c
import numpy as np
from itertools import combinations
from pathlib import Path
from staged_exterior import TensorExteriorPlan
lib=c.CDLL(str(Path(__file__).resolve().with_name('recurrence.so')))
for fn in (lib.inverse,lib.forward):
    fn.argtypes=[c.c_int,c.c_void_p,c.c_void_p,c.c_void_p];fn.restype=None

class Codec:
    def __init__(self,m=74):
        sets=list(combinations(range(m),3)); ix={s:i for i,s in enumerate(sets)}
        self.n=len(sets); self.plan=TensorExteriorPlan(m,3)
        zeta=np.exp((2*np.arange(m)+1)*1j*np.pi/m); z=zeta.copy()
        for _ in range(100): z=zeta*np.exp(np.log(2-z)/m)
        self.V=z[:,None]**np.arange(m); self.Vi=np.linalg.inv(self.V)
        self.delta=np.asarray([np.prod([z[S[j]]-z[S[i]] for i in range(3) for j in range(i+1,3)]) for S in sets])
        rc=np.argmin(abs(z[:,None]-z.conj()[None,:]),axis=0)
        self.conj=np.array([ix[tuple(sorted(rc[list(S)]))] for S in sets])
        self.heads=np.flatnonzero(np.arange(self.n)<self.conj)
        assert len(self.heads)*2==self.n and np.array_equal(self.conj[self.conj],np.arange(self.n))
        def idx(a,b,d):
            a,b,d=sorted((a,b,d))
            return ix.get((a,b+1,d+2),self.n)
        self.rows=np.empty((self.n,5),np.int32)
        for i,(a,b,d) in enumerate(sets):
            b-=1;d-=2
            self.rows[i]=[idx(a-1,b-1,d+2),idx(a-2,b+1,d+1),idx(a,b-1,d+1),idx(a-1,b+1,d),idx(a-2,b,d+2)]
        assert np.all((self.rows==self.n)|(self.rows<np.arange(self.n)[:,None]))
    def encode(self,x,scale):
        a=np.empty(self.n,complex);a[self.heads]=x;a[self.conj[self.heads]]=x.conj()
        s=np.ascontiguousarray(self.plan.apply(a*self.delta,self.Vi),dtype=np.complex128)
        self.check_s=s  # Retain the transform for the independent check after all timers.
        u=np.zeros((self.n+1,2),dtype=np.longdouble)
        lib.inverse(self.n,self.rows.ctypes.data,s.ctypes.data,u.ctypes.data)
        if np.max(abs(u[:-1,1]))>1e-8: raise ArithmeticError('nonreal inverse')
        t=np.rint(u[:-1,0].astype(float).astype(np.longdouble)*scale)
        if not np.max(abs(t)) < 2**60: raise OverflowError('plaintext exceeds signed fast path')
        # Preserve the object-integer representation of the original benchmark.
        return t.astype(np.int64).astype(object)
    def to_schur(self,mx):
        v=np.empty(self.n+1,np.int64);v[-1]=0;v[:-1]=mx
        if v.max()>=2**60 or v.min()<=-2**60: raise OverflowError('six-term sum')
        s=np.empty(self.n,np.int64)
        lib.forward(self.n,self.rows.ctypes.data,v.ctypes.data,s.ctypes.data)
        return s
    def decode(self,mx,scale):
        return (self.plan.apply(self.to_schur(mx).astype(float)/scale,self.V)/self.delta)[self.heads]
