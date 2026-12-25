from pathlib import Path
import math,sys,json,ctypes as c,time,itertools,os
import runtime
runtime.build()
import numpy as np
from sympy import isprime, factorint
from crt_ntt_ring import CRTNTTRing
from monomial_ring import MonomialRing
from capacity_embedding import CapacityEmbedding
from extended_diagnostic_embedding import ExtendedCapacityEmbedding
from diagnostic_bootstrap import phase,encrypt
from run_streamed_bootstrap import sampler
lib=c.CDLL('./mixed.so')
lib.even_mul.argtypes=[c.c_void_p]*3+[c.c_int,c.c_int,c.c_uint64,c.c_uint64]
lib.even_roundtrip.argtypes=[c.c_int,c.c_uint64,c.c_uint64]
def width(m):
    return next(n for n in range(2*m-3,257) if max(factorint(n))<=5)
class Kernel:
    def __init__(self,m,L,p):
        self.m=m;self.L=L;self.q=p;self.n=math.comb(m,3)
        for g in range(2,p):
            w=pow(g,(p-1)//L,p)
            if all(pow(w,L//r,p)!=1 for r in factorint(L)):break
        self.omega=w
        assert lib.even_roundtrip(L,p,w)==0
    def multiply_from_monomial(self,x,y):
        x,y=[np.ascontiguousarray(z,dtype=np.uint64) for z in [x,y]]
        assert x.shape==y.shape==(self.n,)
        out=np.empty_like(x)
        status=lib.even_mul(x.ctypes.data,y.ctypes.data,out.ctypes.data,self.m,self.L,self.q,self.omega)
        assert status==0,status
        return out.view(np.int64)
class Even(CRTNTTRing):
    def __init__(self,m,L=None):
        super().__init__(m,24)
        self.L=L or width(m)
        self.cursor=((1<<60)-2)//self.L*self.L+1
    def _new_kernel(self):
        while not isprime(self.cursor):self.cursor-=self.L
        self.kernels.append(Kernel(self.m,self.L,self.cursor))
        self.cursor-=self.L
def ref(m,x,y):
    # Independent exact sparse expansion, including the largest possible powers.
    idx=list(itertools.combinations(range(m),3));lut={a:i for i,a in enumerate(idx)}
    z=[0]*len(x)
    def fold(t):return [(t,1)] if t<m else [(t-m,-2),(t-m+1,1)]
    for a in np.flatnonzero(x):
        for b in np.flatnonzero(y):
            i,j,k=idx[b]
            for perm in set(itertools.permutations((i,j-1,k-2))):
                for (u,r),(v,s),(w,t) in itertools.product(*(fold(i+j) for i,j in zip(idx[a],perm))):
                    if len({u,v,w})!=3:continue
                    sign=(-1)**((u>v)+(u>w)+(v>w))
                    z[lut[tuple(sorted((u,v,w)))]]+=int(x[a])*int(y[b])*sign*r*s*t
    return z
def test(m):
    B=Even(m);A=MonomialRing(B);n=B.n
    rng=np.random.default_rng(20261222+m)
    x=np.zeros(n,dtype=object);y=x.copy()
    for a in [x,y]:
        a[[0,n-2,n-1,*rng.integers(n,size=7)]]=rng.integers(-2047,2048,size=10).astype(object)
    truth=ref(m,x,y)
    assert np.array_equal(truth,B.multiply_mixed(x,y))
    k=B.kernels[0];p=k.q
    # Reject a proper divisor of the intended transform order.
    t=np.zeros(n,np.uint64)
    assert lib.even_mul(*([t.ctypes.data]*3),m,B.L,p,pow(k.omega,min(factorint(B.L)),p))==2
    x=rng.integers(-20,21,n).astype(object); y=rng.integers(-10,11,n).astype(object)
    z=A.multiply(x,y)
    assert np.array_equal(z,A.multiply(y,x))
    if m==64:
        old=MonomialRing(CRTNTTRing(64,2))
        assert np.array_equal(old.multiply(x,y),z)
    e=CapacityEmbedding(A)
    dec=lambda a:e.decode(a,1)
    lhs,rhs=dec(z),dec(x)*dec(y)
    diff=float(max(abs(lhs-rhs))/max(abs(rhs)))
    assert diff<1e-7
    if m<64:return dict(m=m,L=B.L,relative=diff)
    G=e.V@e.V.conj().T;t=np.array(A.subsets)
    norms=np.sqrt(np.linalg.det(G[t[:,:,None],t[:,None,:]]).real)/abs(e.delta)
    pair=np.maximum(norms,norms[e.conjugate])[e.heads]
    heads=np.sort(e.heads[np.argsort(pair)[:3052]])
    conf=json.loads(Path('../runs/both64j/manifest.json').read_text());q=int(conf['q']);scale=q/16
    slots=np.zeros(n,complex);rr=sampler(102,'messages')
    for j in heads:slots[j]=complex(rr.uniform(-.3,.3),rr.uniform(-.3,.3));slots[e.conjugate[j]]=slots[j].conjugate()
    msg=e.encode(slots,scale)
    # Synthetic fixtures only, one per key. Work directly modulo the existing q.
    E=ExtendedCapacityEmbedding(A)
    cases=[]
    for h in (128,n//2):
        s=np.zeros(n,dtype=object);ids=rng.permutation(n)[:h]
        assert h%2==0
        s[ids[:h//2]]=1;s[ids[h//2:]]=-1
        a=rng.integers(-q//2+1,q//2+1,n).astype(object)
        e0=np.floor(rng.normal(size=n)+.5).astype(np.int64).astype(object)
        pk=(A.normalize(-A.multiply(a,s,q)+e0,q),a)
        u,f,g=[rng.integers(-1,2,n).astype(object) for _ in range(3)]
        c0=A.normalize(A.multiply(pk[0],u,q)+msg+f,q)
        c1=A.normalize(A.multiply(pk[1],u,q)+g,q)
        lift=c0+A.multiply(c1,s);ph=A.normalize(lift,q)
        assert np.array_equal(ph,msg+A.multiply(e0,u)+f+A.multiply(g,s))
        err=abs(E.decode(ph,scale)[heads]-slots[heads])
        delta=A.to_schur(lift-ph)
        assert all(i%q==0 for i in delta)
        I=abs(delta//q)
        cases.append(dict(h=h,max_carry=int(max(I)),rms_carry=math.sqrt(float(sum(I*I))/n),above800=int(sum(I>800)),
            input_max=float(max(err)),input_rms=float(np.sqrt(np.mean(err**2))),phase_peak=float(max(abs(A.to_schur(ph)))/q)))
    return dict(m=m,L=B.L,relative=diff,slots=len(heads),threshold=float(max(norms[heads])),cases=cases)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        obj=test(int(arg));print(obj,flush=True)
        Path('check-'+arg+'.json').write_text(json.dumps(obj,indent=2)+'\n')
