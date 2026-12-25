"""Six real lanes via contractions on disjoint pairs only, k=3.
Algorithm note 02 gives the algebra. No private data, approximate roots only
during compilation. All returned blocks retain diagonal or Johnson-1 support.
"""
from itertools import combinations
from collections import defaultdict
from unittest.mock import patch
from functools import lru_cache
import numpy as np
from scipy.sparse import coo_matrix
import runtime
import sparse_edge_compiler as se
import orbit122
from public_root_precision import inverse_root_vandermonde

def permutation(m,kind='reversebits'):
    n=m.bit_length()-1
    if not isinstance(kind,str):
        a=np.asarray(kind,dtype=int);assert sorted(a)==list(range(m));return a
    if kind=='identity':return np.arange(m)
    if kind=='inv29x60':return np.argsort((29*permutation(m,'reversebits')+60)%m)
    if kind=='reversebits':
        assert 2**n==m
        return np.array([int(format(i,'0%db'%n)[::-1],2) for i in range(m)])
    raise ValueError(kind)

def virtual(m,U,dr,perm):
    f=permutation(m,perm)
    V=U[f,:] if dr=='forward' else U[:,f]
    return V,f

def permutation_sign(T,f):
    u=f[T]
    return ((1-2*(u[:,0]>u[:,1]))*(1-2*(u[:,0]>u[:,2]))*(1-2*(u[:,1]>u[:,2])))

def row(U,i,j):return U[i,j]
def factors(U,I,H,blend):
    """Weighted reduced rows for a batch of output sets. For removed i at
    position r, return v_i multiplied by the normalized pivot weight / det.
    Determinants occur only in numerators. Singular contributions vanish.
    """
    a=I.shape[1]-1
    count=len(I)
    if not a:
        yield 0,U[I[:,0],:]
        return
    candidates=[];total=np.zeros(count,dtype=U.real.dtype)
    for r in range(a+1):
        i=I[:,r];p=[I[:,j] for j in range(a+1) if j!=r];u=p[0]
        if a==1:
            d=U[u,u]
            v=U[i,:]*d[:,None]-U[i,u,None]*U[u,:]
        else:
            w=p[1]
            d=U[u,u]*U[w,w]-U[u,w]*U[w,u]
            b=U[i,u]*U[w,w]-U[i,w]*U[w,u]
            c=U[i,w]*U[u,u]-U[i,u]*U[u,w]
            v=U[i,:]*d[:,None]-U[u,:]*b[:,None]-U[w,:]*c[:,None]
        for x in (*p,*H.T):v[np.arange(count),x]=0
        if blend=='energy':
            den=(v.real*v.real+v.imag*v.imag).sum(axis=1)
            assert (den>0).all()
        elif blend=='minor':den=np.ones_like(total)
        elif blend=='equal':
            den=abs(d)**2
            if not (den>0).all():raise ArithmeticError('singular pivot')
        else:raise ValueError(blend)
        total+=abs(d)**2/den
        candidates.append((v,d.conjugate()/den))
    if not (np.isfinite(total)&(total>0)).all():raise ArithmeticError('no pivot')
    for r,(v,fac) in enumerate(candidates):yield r,v*((a+1)*fac/total)[:,None]

def sets(T,a,h):
    if a==0:return T[:,[h]],np.delete(T,h,axis=1)
    if a==1:return np.delete(T,h,axis=1),T[:,[h]]
    return T,np.empty((len(T),0),int)

def lines(T,U,a,h,blend='energy',chunk=1024):
    """Return rows, source labels and positions without expanding to N by N."""
    m=U.shape[0];j=np.arange(m,dtype=int)[None,:]
    rank=np.zeros((m,m,m),np.int32);rank[tuple(T.T)]=np.arange(len(T))
    norm=np.sqrt(U.real.dtype.type((a+1)*(3-a)))
    for start in range(0,len(T),chunk):
        I,H=sets(T[start:start+chunk],a,h);cnt=len(I)
        for r,v in factors(U,I,H,blend):
            P=np.delete(I,r,axis=1);base=np.concatenate((P,H),axis=1);base.sort(axis=1)
            u,w=base[:,0,None],base[:,1,None]
            valid=(j!=u)&(j!=w)
            # Sorting j and the two common elements also supplies a proof of locality.
            low=np.minimum(u,j);high=np.maximum(w,j);mid=u+w+j-low-high
            index=rank[low,mid,high]
            if a==0:lab=np.zeros_like(index)
            else:
                x=P[:,0,None] if a==1 else j
                lab=(x>low).astype(np.int8)+(x>mid).astype(np.int8)
            sign=np.full((cnt,m),(-1)**(a-r),np.int8)
            for t in H.T:sign*=1-2*(t[:,None]<j)
            v=v*sign/norm
            for s in (range(3) if a else range(1)):
                y,z=np.nonzero(valid&(lab==s))
                if len(y):yield (h,s),(y+start).astype(np.int32),index[y,z],v[y,z]

def stage(plan,U,a,blend='energy'):
    T=np.asarray(plan.sets[3]);N=len(T)
    blocks={}
    for h in (range(3) if a<2 else range(1)):
        rows=defaultdict(list)
        for key,y,x,v in lines(T,U,a,h,blend):rows[key].append((y,x,v))
        for key,parts in rows.items():
            i,j,v=map(np.concatenate,zip(*parts))
            M=coo_matrix((v,(i,j)),shape=(N,N)).tocsr();M.eliminate_zeros()
            blocks[key]=M
    return blocks

def circuit(m,roots,conjugate,direction,perm='reversebits',blend='energy'):
    def reduced(plan,U,a):
        V,f=virtual(m,U,direction,perm)
        raw=stage(plan,V,a,blend)
        if (direction,a) in [('forward',2),('backward',0)]:
            signs=permutation_sign(np.asarray(plan.sets[3]),f)
            signs=signs[:,None] if direction=='forward' else signs[None,:]
            raw={k:v.multiply(signs).tocsr() for k,v in raw.items()}
        return raw
    # Retain the original real/imaginary conversion and boundary diagonals.
    with patch.object(se,'sparse_stage_blocks',reduced):return orbit122.circuit(m,roots,conjugate,direction)

def matrix(m,roots,direction):
    rm=np.sqrt(roots.real.dtype.type(m))
    return inverse_root_vandermonde(roots)*rm if direction=='forward' else roots[:,None]**np.arange(m)/rm
