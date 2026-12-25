"""Final scaling of a bounded raw Schur product. Public parameters only."""
import numpy as np, ctypes as c,os,math
from functools import lru_cache
from split_rns import R,MASK,fixed,N
from words import extent
def center(u,q):
    return (u+q//2)%q-q//2
@lru_cache(None)
def lib():
    L=c.CDLL('next/fast10/liboutwords.so');i=c.c_int;v=c.c_void_p
    L.raw_words.argtypes=[i]*4+[v]*5+[c.c_uint64,v]
    assert L.start()==214
    return L
@lru_cache(32)
def table(ps,M,B):
    lib()
    T=math.prod(ps);w=extent(B)
    assert len(ps)<=24 and M>0 and B>0 and M%2 and B%2
    assert all(2**40<p<2**60 for p in ps) and w in [1,2,3,4,5,7,9,14,16,19]
    factors=[];weights=[]
    def part(t):
        return [*fixed(abs(t),M),MASK if t<0 else 1]
    for p in (*ps,1):
        t=T//p
        a=center(t,M)
        b=center(B*a,M)
        h=(B*a-b)//M
        factors.append([(R*pow(t,-1,p))%p if p>1 else 0,*part(a),*part(b)])
        row=[]
        for _ in range(w):
            d=center(h,R)
            h=(h-d)//R
            row.append(d)
        assert h==0
        weights.append(row)
    return np.array(ps,np.uint64),np.array(factors,np.uint64),np.array(weights,np.int64),np.array([B>>(64*i)&MASK for i in range(w)],np.uint64)
def convert(data,ps,M,B):
    ps=tuple(ps);m,d,q,b=table(ps,M,B)
    assert data.dtype==np.uint64 and data.flags.c_contiguous and data.shape[0]==len(ps)
    assert data.shape[-1]==N
    n=math.prod(data.shape[1:-1])
    output=np.empty(data.shape[1:]+(len(b),),np.uint64)
    rc=lib().raw_words(len(b),len(ps),n,int(os.getenv('RS_TEAM','48')),
             *(a.ctypes.data for a in (m,d,q,b,data)),2*(len(ps)+1)*8436,output.ctypes.data)
    if rc not in (0,8):raise ValueError('raw projection status '+str(rc))
    return rc,output
