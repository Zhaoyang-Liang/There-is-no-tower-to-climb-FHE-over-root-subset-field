"""Exact balanced digit residues via checked fractional carries."""
import numpy as np,math,ctypes as ct,os
from functools import lru_cache
R=1<<64;B=1<<58;MASK=R-1
N=64824
@lru_cache(None)
def lib():
    f=ct.CDLL('next/fast10/digits.so')
    f.split_rns.argtypes=[ct.c_int]*5+[ct.c_void_p]*6+[ct.c_uint64]+[ct.c_void_p]
    assert f.start()==214
    return f
def fixed(a,b):
    q=(a%b)*(R**2)//b
    return q&MASK,q>>64
@lru_cache(64)
def tables(P,Y,G,K,d,factor):
    assert K%2==1 and G%2==1 and 1<=d<=4 and K<G**d and len(P)<=21
    assert Y[:len(P)]==P and all(0<q<1<<60 for q in Y)
    f=[];m=math.prod(P)
    for p in P:
        v=pow(m//p,-1,p)
        f.append([factor*v*R%p]+[a for h in range(d) for a in fixed(K,G**h*p)])
    drivers=np.empty((len(Y),d,len(P)+4),np.uint64)
    for j,p in enumerate(Y):
        for h in range(d):
            A=G**h
            whole=K//A
            drivers[j,h]=[(K//(A*q))*R%p for q in P]+[(-whole)*R%p,R%p,(8*whole-64)%p,(-G)*R%p]
    return np.asarray(P,np.uint64),np.asarray(Y,np.uint64),np.array(f,np.uint64),drivers,np.array([(K%G**h)*B//G**h for h in range(d)],np.uint64)
def digits(op,z,l,factor,compare=False):
    m=op.M[l];K=int(op.L[l]);item=op.joined.plans[K]
    P=tuple(op.native_map[m]);Y=tuple(item.ps)
    d=item.d;lanes=z.shape[1]
    assert z.shape==(len(P),lanes,N) and z.flags.c_contiguous and z.dtype==np.uint64
    assert m==math.prod(P) and op.convert.row_sum==8436
    ps,ys,f,v,part=tables(P,Y,int(op.ev.base),K,d,factor)
    # Each digit uses its own fractional correction for K/G**h.
    # Include the carry times the truncation of the fixed fractional constant.
    margin=(4*len(P)+32)*op.convert.row_sum
    dst=np.empty((len(Y),lanes,d,N),np.uint64)
    rc=lib().split_rns(d,len(P),len(Y),lanes,int(os.getenv('RS_TEAM','48')),
        ps.ctypes.data,ys.ctypes.data,f.ctypes.data,v.ctypes.data,z.ctypes.data,
        part.ctypes.data,margin,dst.ctypes.data)
    if rc not in (0,8):raise ValueError('digit residue status '+str(rc))
    if rc==8 or compare or os.getenv('FAST10_TEST_DIGITS')=='1':
        y=op.recover(z,P,m//2,m)
        w=op.linear([(factor,y)],K,num=K,den=m)
        ref=op.rns(op.digits(w,d),item.ps)
        if rc==8:
            op.stats['digit_fallbacks']+=1
            return ('residues',ref)
        assert np.array_equal(dst,ref),(l,d,factor,np.count_nonzero(dst!=ref),tuple(q[0] for q in np.where(dst!=ref)))
    op.stats['digit_conversion_checked']+=N*lanes*(d+1)
    return ('residues',dst)
def generate(s,edit):
    s=edit(s,'        return op.recover(z,ps,m//2,m)','''        if getattr(op,'direct_split',False):return z
        return op.recover(z,ps,m//2,m)''')
    s=edit(s,'        u=op.linear([(factor,self.raw(terms,l,h))],K,num=K,den=m)','''        if getattr(op,'direct_split',False):
            from split_rns import digits
            u=digits(op,self.raw(terms,l,h),l,factor)
        else:u=op.linear([(factor,self.raw(terms,l,h))],K,num=K,den=m)''')
    s=edit(s,'        u=op.linear([(1,op.recover(z,ps,m//2,m))],K,num=K,den=m)','''        if getattr(op,'direct_split',False):
            from split_rns import digits
            u=digits(op,z,l,1)
        else:u=op.linear([(1,op.recover(z,ps,m//2,m))],K,num=K,den=m)''')
    return s
