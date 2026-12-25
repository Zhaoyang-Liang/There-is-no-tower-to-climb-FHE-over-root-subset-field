"""Local additive compounds, Newton's identities and two-lane transport.
This compiler operates strictly on public matrices and the orbit involution.
"""
import numpy as np
from scipy.sparse import coo_matrix
import runtime
import sparse_edge_compiler as se
from staged_exterior import StagedExterior
from disjoint import matrix

def additive(T,A):
    """Third additive compound on increasing triples, at most 1+3(m-3) nonzeros per row."""
    m=len(A);n=len(T)
    index=np.zeros((m,m,m),np.int32)
    index[tuple(T.T)]=np.arange(n,dtype=np.int32)
    num=n*(3*m-8)
    x=np.empty(num,np.int32);y=np.empty_like(x);v=np.empty(num,dtype=A.dtype)
    x[:n]=y[:n]=np.arange(n);v[:n]=A.diagonal()[T].sum(axis=1)
    j=np.arange(m,dtype=np.int32)[None,:];pos=n
    for start in range(0,n,1536):
        H=T[start:start+1536]
        k,t=np.nonzero((j!=H[:,0,None])&(j!=H[:,1,None])&(j!=H[:,2,None]))
        for r in range(3):
            a,b=np.delete(H,r,axis=1)[k].T
            lo=np.minimum(a,t);hi=np.maximum(b,t);mi=a+b+t-lo-hi
            span=slice(pos,pos+len(t))
            x[span]=index[lo,mi,hi];y[span]=k+start
            v[span]=A[H[k,r],t]*((-1)**r)*np.where((a<t)&(t<b),-1,1)
            pos+=len(t)
    assert pos==num
    G=coo_matrix((v,(y,x)),shape=(n,n)).tocsr()
    assert G.nnz==num
    G.eliminate_zeros()
    return G

def vandermonde(roots,T):
    z=roots[T]
    return (z[:,1]-z[:,0])*(z[:,2]-z[:,0])*(z[:,2]-z[:,1])/np.sqrt(roots.real.dtype.type(len(roots)))**3

def real_blocks(L,bar,delta,dr,origin,last,off):
    """Allow both boundary maps on a single edge, including the bypass to F3/B3."""
    J=np.where(np.arange(len(bar))<bar,1j,-1j)
    row=lambda a,d:a.multiply(d[:,None]).tocsr()
    col=lambda a,d:a.multiply(d[None,:]).tocsr()
    if dr=='forward' and origin:L=col(L,delta)
    if dr=='backward' and last:L=row(L,1/delta)
    p,q=se.real_sparse(L,bar)
    if origin:
        if dr=='forward':pairs=[(p,q)]
        else:
            qj=col(q,J);pj=col(p,J)
            pairs=[((p+qj)*.5,(q-pj)*.5),((p-qj)*.5,(q+pj)*.5)]
    else:pairs=[(p,q),(-q,p)]
    blocks={}
    for h,(u,v) in enumerate(pairs):
        if last and dr=='forward':
            vj=row(v,J);outs=[u+vj,u-vj]
        elif last:outs=[u]
        else:outs=[u,v]
        for i,w in enumerate(outs):
            w=w.tocsr();w.eliminate_zeros()
            if w.nnz:blocks[(i,h+off)]=w
    return blocks

def circuit(roots,T,bar,dr,c1=2,c2=6):
    """Yield one public stage at a time. Entries j>=2 refer to the original input."""
    U=matrix(len(roots),roots,dr);D=vandermonde(roots,T)
    c1=U.real.dtype.type(c1);c2=U.real.dtype.type(c2)
    assert c1>0 and c2>0
    U2=U@U
    g=additive(T,U)
    yield real_blocks(g*(1/c1),bar,D,dr,True,False,0)
    for a in (1,2):
        scale=c1/c2 if a==1 else c2/6
        main=real_blocks(g*scale,bar,D,dr,False,a==2,0)
        other=additive(T,U2 if a==1 else U2@U)
        skip=real_blocks(other*(-3/c2 if a==1 else U.real.dtype.type(1)/3),bar,D,dr,True,a==2,2)
        del other
        main.update(skip);del skip
        yield main
        del main

def apply(blocks,v,orig):
    x=v if orig is None else np.concatenate((v,orig))
    out=np.zeros((max(o for o,j in blocks)+1,x.shape[1]),dtype=np.clongdouble)
    for (o,j),k in blocks.items():out[o]+=k@x[j]
    return out

def check_action(m,roots,plan,T,dr):
    U=matrix(m,roots,dr)
    rng=np.random.default_rng(911+m)
    v=rng.normal(size=len(T))+1j*rng.normal(size=len(T))
    expected=plan.apply(v,np.asarray(U,complex))[0]
    G=additive(T,U)
    z=G@v;y=G@z-3*(additive(T,U@U)@v);out=(G@y+2*(additive(T,U@U@U)@v))/6
    error=float(abs(out-expected).max())
    assert error<1e-9
    return dict(direction=dr,error=error,n=len(T),nnz=G.nnz,peak1=float(abs(z).max()),peak2=float(abs(y).max()))

if __name__=='__main__':
    import json,sys
    from public_root_precision import extended_roots
    for m in map(int,sys.argv[1:]):
        roots=extended_roots(m);plan=StagedExterior(m,3);T=np.asarray(plan.sets[3])
        bar=np.array([plan.indices[3][tuple(m-1-t[::-1])] for t in T])
        rng=np.random.default_rng(3000+m)
        z=rng.normal(size=len(T))+1j*rng.normal(size=len(T))
        v=((z+z[bar].conj())/2)[None,:]
        original=v
        target=plan.apply(np.array(v[0]*vandermonde(roots,T),complex),np.array(matrix(m,roots,'forward'),complex))[0]
        for dr in ('forward','backward'):
            stats=check_action(m,roots,plan,T,dr);stats['blocks']=[]
            origin=v
            for a,g in enumerate(circuit(roots,T,bar,dr)):
                v=apply(g,v,origin if a else None)
                error=float(abs(v[:,bar]-v.conj()).max())
                assert error<1e-9
                stats['blocks'].append([len(g),len(v),error]);del g
            if dr=='forward':err=abs(np.where(np.arange(len(T))<bar,v[0],v[1])-target).max()
            else:err=abs(v-original).max()
            stats['real_error']=float(err)
            assert err<1e-9
            print(json.dumps(stats),flush=True)
