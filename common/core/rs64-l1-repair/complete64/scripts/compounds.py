"""Coefficient implementation of a one-substitution block on Schur vectors.
All rounded maps live in the original integer order. The commutator removes
the diagonal exactly, so the existing 3*(m-3) root-substitution keys suffice.
"""
import numpy as np
from itertools import combinations
import runtime
from public_root_precision import inverse_root_vandermonde
from newton import additive

def companion(m):
    X=np.zeros((m,m),dtype=object)
    for i in range(m-1):X[i+1,i]=1
    X[0,-1]=-2;X[1,-1]=1
    return X

def polynomial_matrix(x):
    # Column j represents t^j times the coefficient vector x mod t^m-t+2.
    d=np.asarray(x,dtype=object);a=np.empty((len(d),len(d)),object)
    for j in range(len(d)):
        a[:,j]=d
        high=d[-1];d=np.roll(d,1);d[0]=-2*high;d[1]+=high
    return a
def quant(x,q):
    if not np.isfinite(x).all() or np.max(abs(x))*q>=2**62:raise ValueError('coefficient range')
    return np.rint(x*np.longdouble(q)).astype(np.int64).astype(object)
def pack(mats):
    d=np.array(mats,dtype=object)
    if np.max(abs(d))>=2**62:raise ValueError('int64 guard')
    return np.ascontiguousarray(d,dtype=np.int64)
def compile_block(roots,A,q):
    """Real and imaginary integer blocks for delta^{-1}D(A)delta.
    For A with arbitrary complex entries the split is on the *coefficient*
    side where conjugation is ordinary componentwise complex conjugation.
    """
    m=len(roots)
    V=roots[:,None]**np.arange(m);Vi=inverse_root_vandermonde(roots)
    X=companion(m)
    g=roots[:,None]-roots[None,:];np.fill_diagonal(g,1)
    B=A/g;np.fill_diagonal(B,0)
    G=Vi@B@V
    w=Vi@np.diag(A)
    def one(part):
        b=quant(part(G),q);d=quant(part(w),q)
        off=X@b-b@X
        diag=polynomial_matrix(d)
        return pack((off,diag))
    return one(np.real),one(np.imag)

def clear_error(roots,A,q,blocks):
    m=len(roots);V=roots[:,None]**np.arange(m);Vi=inverse_root_vandermonde(roots)
    z=lambda k:np.asarray(blocks[0][k],np.clongdouble)+1j*np.asarray(blocks[1][k],np.clongdouble)
    off,diag=[V@(z(k)/np.longdouble(q))@Vi for k in range(2)]
    diff=abs(off+diag-A)
    return dict(max_error=float(diff.max()),row_sum=float(diff.sum(axis=1).max()),
                offdiag_leakage=float(abs(off.diagonal()).max()),
                diag_leakage=float(abs(diag-np.diag(diag.diagonal())).max()),
                peak_int=max(int(np.max(abs(b))) for b in blocks))

def small_test():
    from exact_trace import DenseSmallRing
    from fast_phi import FastPhi
    m=8;L=m-3;T=np.array(list(combinations(range(m),3)))
    R=DenseSmallRing(m);F=FastPhi(R);X=companion(m);N=len(T)
    rng=np.random.default_rng(3434)
    def sample(*args):return rng.integers(-8,9,size=args,dtype=np.int64).astype(object)
    def D(A,c):
        # Small exact action with no numerical interpolation.
        assert np.max(abs(A))<10**6
        G=additive(T,A.astype(np.int64)).toarray().astype(object)
        return G@c
    cases=0
    for trial in range(6):
        B=sample(m,m);Z=X@B-B@X;J=polynomial_matrix(sample(m))
        s=sample(N);f=F(s);c=sample(N)
        got=R.multiply(D(J,c),s)
        expected=D(Z+J,R.multiply(c,s))
        z=Z
        for a in range(3):
            zz=z
            for b in range(L):
                got+=R.multiply(D(zz,c),f[a*L+b]);zz=zz@X
            z=X@z
        assert np.array_equal(got,expected),(trial,max(abs(got-expected)))
        cases+=1
    return dict(m=m,cases=cases,compared=N*cases,exact=True)

if __name__=='__main__':
    import sys,json
    from public_root_precision import extended_roots
    from newton import matrix
    print(json.dumps(small_test()),flush=True)
    for m in (8,16,32,64):
        z=extended_roots(m);V=z[:,None]**np.arange(m);X=np.array(companion(m),np.longdouble)
        assert np.max(abs(V@X-z[:,None]*V))<1e-13
        for dr in ('forward','backward'):
            A=matrix(m,z,dr);q=(1<<58)+2779 if dr=='forward' else (1<<54)+159
            for j,a in enumerate((A,A@A,A@A@A),1):
                B=compile_block(z,a,q)
                stats=clear_error(z,a,q,B)
                assert stats['row_sum']<1e-10 and stats['offdiag_leakage']<1e-13 and stats['diag_leakage']<1e-13
                print(json.dumps(dict(m=m,direction=dr,power=j,**stats)),flush=True)
