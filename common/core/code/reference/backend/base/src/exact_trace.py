"""Exact k=3 auxiliary algebra and common-secret-function trace interface.

Diagnostic dense implementation, intentionally restricted to small m. All
quotient arithmetic and trace identities use Python integers. It implements
B=A[u,v]/(g(u),h(v)); no independent B-secret is introduced.
"""
import itertools
import numpy as np
from subset_ring import SubsetRing


class DenseSmallRing(SubsetRing):
    def __init__(self,m):
        super().__init__(m)
        if self.n>56:raise ValueError('Dense diagnostic ring limited to N<=56')
        eye=np.eye(self.n,dtype=object)
        T=np.empty((self.n,self.n,self.n),dtype=object)
        for i in range(self.n):
            for j in range(i,self.n):
                T[:,i,j]=T[:,j,i]=super().multiply(eye[i].tolist(),eye[j].tolist())
        self.table=T.reshape(self.n,-1)
        self.one=np.array(self.one,dtype=object)

    def multiply(self,x,y,q=None):
        z=self.table@np.multiply.outer(x,y).ravel()
        return z if q is None else (z+q//2)%q-q//2

    def normalize(self,x,q=None):
        z=np.array(x,dtype=object)
        return z if q is None else (z+q//2)%q-q//2

    def mult_matrix(self,x):
        return np.column_stack([self.multiply(x,np.eye(self.n,dtype=object)[j]) for j in range(self.n)])


class SparseSmallRing(DenseSmallRing):
    """Same exact multiplication tensor; omit zero integer products.

    This only improves the diagnostic kernel, not the asymptotic algorithm.
    """
    def __init__(self,m):
        super().__init__(m)
        rows,cols=np.nonzero(self.table)
        self.flat_indices=cols
        self.weights=self.table[rows,cols]
        self.starts=np.searchsorted(rows,np.arange(self.n))
        if len(set(rows.tolist()))!=self.n:raise ValueError('Empty product row')

    def multiply(self,x,y,q=None):
        x=np.asarray(x,dtype=object);y=np.asarray(y,dtype=object)
        # Form each potentially large x_i*y_j only once. Repeating it for every
        # nonzero structure constant was slower than dense arithmetic at 2048 bits.
        products=np.multiply.outer(x,y).ravel()
        terms=self.weights*products[self.flat_indices]
        z=np.add.reduceat(terms,self.starts)
        return z if q is None else (z+q//2)%q-q//2


class TraceAlgebra:
    def __init__(self,ring):
        self.A=ring;self.m=ring.m;self.n=ring.n;self.vdeg=self.m-3;self.d=3*self.vdeg
        self.powers=list(itertools.product(range(3),range(self.vdeg)))
        self.e=[ring.one]+[ring.normalize(ring.elementary(ring.one,r)) for r in (1,2,3)]
        self.h=[ring.normalize(x) for x in ring.complete(ring.one,self.vdeg)]
        self.one=self.embed(ring.one)
        self.u=self.shift(self.one,1,0);self.v=self.shift(self.one,0,1)
        self.prime=[self.one]
        minus_u=-self.u;v_minus_u=self.v-self.u
        for r in (1,2,3):
            tail=np.zeros_like(self.one);power=self.one
            for j in range(r):
                tail+=self.scale(power,self.e[r-1-j]);power=self.multiply(power,minus_u)
            self.prime.append(self.embed(self.e[r])+self.multiply(v_minus_u,tail))
        # Images of all Schur basis elements under the actual root-swap map.
        images=[]
        for l1,l2,c in ring.partitions:
            shifted=self.one
            for _ in range(c):shifted=self.multiply(shifted,self.prime[3])
            a,b=l1-c,l2-c
            first=self.complete_prime(shifted,b)
            hi=self.complete_prime(first[b],a)[a]
            lo=self.complete_prime(first[b-1],a+1)[a+1] if b else 0
            images.append(hi-lo)
        self.F=np.stack(images,axis=-1) # d,N,N
        basis=[]
        for rho in range(self.d):
            x=np.zeros((self.d,self.n),dtype=object);x[rho]=ring.one;basis.append(x)
        self.basis=basis
        self.gram=np.empty((self.d,self.d,self.n),dtype=object)
        for r in range(self.d):
            for s in range(r,self.d):
                tr=self.trace_direct(self.multiply(basis[r],basis[s]))
                self.gram[r,s]=self.gram[s,r]=tr

    def embed(self,x):
        z=np.zeros((self.d,self.n),dtype=object);z[0]=x;return z

    def reduce(self,raw):
        A=self.A
        raw=raw.copy()
        for i in range(raw.shape[0]-1,2,-1):
            for j in range(raw.shape[1]):
                c=raw[i,j].copy()
                if any(c):
                    for r in (1,2,3):raw[i-r,j]+=(-1)**(r+1)*A.multiply(c,self.e[r])
                raw[i,j]=0
        for j in range(raw.shape[1]-1,self.vdeg-1,-1):
            for i in range(min(3,raw.shape[0])):
                c=raw[i,j].copy()
                if any(c):
                    for r in range(1,self.vdeg+1):raw[i,j-r]-=A.multiply(c,self.h[r])
                raw[i,j]=0
        return raw[:3,:self.vdeg].reshape(self.d,self.n)

    def shift(self,x,du,dv):
        z=np.zeros((3+du,self.vdeg+dv,self.n),dtype=object)
        z[du:du+3,dv:dv+self.vdeg]=x.reshape(3,self.vdeg,self.n)
        return self.reduce(z)

    def scale(self,x,a):return np.array([self.A.multiply(c,a) for c in x],dtype=object)

    def multiply(self,x,y,q=None):
        z=np.zeros((5,2*self.vdeg-1,self.n),dtype=object)
        for r,(i,j) in enumerate(self.powers):
            if not any(x[r]):continue
            for s,(h,l) in enumerate(self.powers):
                if any(y[s]):z[i+h,j+l]+=self.A.multiply(x[r],y[s])
        out=self.reduce(z)
        return out if q is None else self.A.normalize(out,q)

    def complete_prime(self,x,degree):
        values=[x]
        for a in range(1,degree+1):
            z=np.zeros_like(x)
            for r in range(1,min(3,a)+1):z+=(-1)**(r+1)*self.multiply(self.prime[r],values[a-r])
            values.append(z)
        return values

    def phi(self,x):return self.F@np.asarray(x,dtype=object)

    def trace_direct(self,x):
        z=np.zeros(self.n,dtype=object)
        for r,(i,j) in enumerate(self.powers):z+=self.shift(x,i,j)[r]
        return z

    def pair(self,x,y):
        z=np.zeros(self.n,dtype=object)
        for r in range(self.d):
            if not any(x[r]):continue
            for s in range(self.d):
                if any(y[s]):z+=self.A.multiply(self.A.multiply(x[r],y[s]),self.gram[r,s])
        return z

    def L_values(self,w,c1,q=None):
        z=self.multiply(w,self.phi(c1),q)
        out=[]
        for r in range(self.d):
            v=np.zeros(self.n,dtype=object)
            for s in range(self.d):
                v+=self.A.multiply(z[s],self.gram[s,r])
            out.append(self.A.normalize(v,q))
        return np.array(out,dtype=object)

    def operator(self,v,w):
        eye=np.eye(self.n,dtype=object)
        return np.column_stack([self.A.multiply(v,eye[j])+self.pair(w,self.F[:,:,j]) for j in range(self.n)])

    def verify(self,seed=1):
        import random
        rng=random.Random(seed);A=self.A
        rand=lambda:np.array([rng.randint(-2,2) for _ in range(self.n)],dtype=object)
        for _ in range(3):
            x,y=rand(),rand();w=np.array([rand() for _ in range(self.d)],dtype=object)
            assert np.array_equal(self.phi(A.multiply(x,y)),self.multiply(self.phi(x),self.phi(y)))
            assert np.array_equal(self.trace_direct(self.multiply(w,self.phi(x))),self.pair(w,self.phi(x)))
            L=self.L_values(w,x)
            rhs=sum((A.multiply(L[r],self.phi(y)[r]) for r in range(self.d)),np.zeros(self.n,dtype=object))
            assert np.array_equal(rhs,self.pair(w,self.phi(A.multiply(x,y))))
        return dict(phi_multiplicative=True,trace_and_L_identities=True,m=self.m,N=self.n,d=self.d)
