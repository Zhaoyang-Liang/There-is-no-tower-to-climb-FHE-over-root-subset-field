"""Exact root-swap map without storing the d*N*N family of linear matrices.

Schur branching is accumulated using degree-wise 2D rectangle prefix sums.
u is the removed root, v the inserted root. Only the top v power needs reduction.
"""
import itertools
import numpy as np

class FastPhi:
    def __init__(self,ring):
        self.A=ring;self.m=ring.m;self.n=ring.n;self.L=ring.m-3;self.d=3*self.L
        S=np.asarray(list(itertools.combinations(range(self.m),3)))
        self.lam=np.column_stack((S[:,2]-2,S[:,1]-1,S[:,0]));self.degrees=self.lam.sum(axis=1)
        self.pairs=np.asarray([(a,b) for b in range(self.L+1) for a in range(b,self.L+1)])
        self.small=len(self.pairs)
        a,b=self.pairs.T
        self.aa,self.bb=a,b
        index=lambda a,b:b*(2*self.m-b-3)//2+(a-b)
        self.first=a>b;self.second=b>0
        self.minus_a=index(a[self.first]-1,b[self.first])
        self.minus_b=index(a[self.second],b[self.second]-1)
        self.minus_ab=index(a[self.second]-1,b[self.second]-1)

    def __call__(self,x,q=None):
        dtype=object if q is None else np.int64
        if q is not None and 4*self.n*q>=1<<62:raise OverflowError('Prefix accumulation int64 bound')
        x=np.asarray(x,dtype=dtype)
        if q is not None:x=x%q
        lam=self.lam;L=self.L
        difference=np.zeros((3*L+1,L+2,L+2),dtype=dtype)
        for a,b,sign in [(lam[:,1],lam[:,2],1),(lam[:,0]+1,lam[:,2],-1),
                         (lam[:,1],lam[:,1]+1,-1),(lam[:,0]+1,lam[:,1]+1,1)]:
            np.add.at(difference,(self.degrees,a,b),sign*x)
        difference=np.cumsum(difference,axis=1)
        if q is not None:difference%=q
        difference=np.cumsum(difference,axis=2)
        if q is not None:difference%=q
        degrees=np.arange(L+1)[:,None]+self.aa[None,:]+self.bb[None,:]
        coefficients=difference[degrees,self.aa[None,:],self.bb[None,:]]
        raw=np.zeros((3,L+1,self.n),dtype=dtype)
        raw[0,:,:self.small]=coefficients
        for j in range(L+1):
            np.add.at(raw[1,j],self.minus_a,-coefficients[j,self.first])
            np.add.at(raw[1,j],self.minus_b,-coefficients[j,self.second])
            np.add.at(raw[2,j],self.minus_ab,coefficients[j,self.second])
        if q is not None:raw%=q
        out=raw[:,:L,:].copy()
        for i in range(3):
            values=self.A.complete(raw[i,L],L,q)
            for j in range(1,L+1):
                out[i,L-j]-=np.asarray(values[j],dtype=dtype)
                if q is not None:out[i,L-j]%=q
        return out.reshape(self.d,self.n)
