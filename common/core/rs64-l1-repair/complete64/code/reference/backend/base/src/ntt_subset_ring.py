"""Exact k=3 multiplication via alternating tensor times symmetric tensor.

All arithmetic here is modular integer arithmetic. No floating-point FFT is used.
The temporary tensor side is 2m; there is no N^3 multiplication table.
"""
import itertools
import numpy as np
from integer_basis import IntegerBasisChange

class NTTSubsetRing:
    def __init__(self,m,prime=998244353,primitive_root=3,basis=None):
        if m<4 or m&(m-1):raise ValueError('Power-of-two m required')
        self.m=m;self.side=2*m;self.q=int(prime)
        if not 3<self.q<1<<31 or (self.q-1)%self.side:raise ValueError('NTT modulus not supported')
        omega=pow(int(primitive_root),(self.q-1)//self.side,self.q)
        if pow(omega,self.side,self.q)!=1 or pow(omega,self.side//2,self.q)==1:raise ValueError('Incorrect NTT root order')
        self.omega=omega;self.basis=basis or IntegerBasisChange(m)
        self.n=self.basis.n;self.subsets=self.basis.subsets
        perms=list(itertools.permutations(range(3)))
        self.alt_coords=tuple(np.concatenate([self.subsets[:,p] for p in perms]).T)
        self.sources=np.tile(np.arange(self.n),6)
        self.signs=np.concatenate([np.full(self.n,(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)),dtype=np.int64) for p in perms])
        self.mono_coords=tuple(np.concatenate([self.basis.partitions[:,p] for p in perms]).T)
        bits=self.side.bit_length()-1
        self.rev=np.asarray([int(f'{i:0{bits}b}'[::-1],2) for i in range(self.side)])
        self.twiddles={}
        for inv in (False,True):
            w=pow(omega,-1,self.q) if inv else omega
            self.twiddles[inv]=[np.asarray([pow(w,j*self.side//width,self.q) for j in range(width//2)],dtype=np.int64) for width in (1<<i for i in range(1,bits+1))]

    def _axis(self,a,axis,inverse):
        y=np.moveaxis(a,axis,-1)[...,self.rev].copy()
        flat=y.reshape(-1,self.side)
        for twiddle in self.twiddles[inverse]:
            half=len(twiddle);blocks=flat.reshape(-1,self.side//(2*half),2*half)
            u=blocks[...,:half].copy();v=(blocks[...,half:]*twiddle)%self.q
            blocks[...,:half]=(u+v)%self.q
            blocks[...,half:]=(u-v)%self.q
        return np.moveaxis(y,-1,axis)

    def transform(self,a,inverse=False):
        from native_ntt import available,transform
        if available():return transform(a,self.side,self.q,self.omega,inverse)
        for axis in range(3):a=self._axis(a,axis,inverse)
        if inverse:a=(a*pow(self.side**3,-1,self.q))%self.q
        return a

    def reduce(self,a):
        for axis in range(3):
            z=np.moveaxis(a,axis,-1);hi=z[...,self.m:]
            # deg per variable <= 2m-4 before reduction; no recursive fold is needed.
            if np.any(hi[...,-1]):raise ArithmeticError('Unexpected high convolution degree')
            low=(z[...,:self.m]-2*hi)%self.q
            low[...,1:]=(low[...,1:]+hi[...,:self.m-1])%self.q
            a=np.moveaxis(low,-1,axis)
        return a

    def multiply(self,x,y,verify_alternating=False):
        x=np.asarray(x,dtype=np.int64)%self.q;y=np.asarray(y,dtype=np.int64)%self.q
        mono=self.basis.to_monomial(y,self.q)
        return self.multiply_from_monomial(x,mono,verify_alternating)

    def multiply_from_monomial(self,x,mono,verify_alternating=False):
        x=np.asarray(x,dtype=np.int64)%self.q;mono=np.asarray(mono,dtype=np.int64)%self.q
        a=np.zeros((self.side,)*3,dtype=np.int64);b=np.zeros_like(a)
        a[self.alt_coords]=(x[self.sources]*self.signs)%self.q
        b[self.mono_coords]=mono[self.sources]
        c=self.reduce(self.transform((self.transform(a)*self.transform(b))%self.q,True))
        out=c[tuple(self.subsets.T)].copy()
        if verify_alternating:
            expected=np.zeros((self.m,)*3,dtype=np.int64)
            expected[self.alt_coords]=(out[self.sources]*self.signs)%self.q
            if not np.array_equal(c,expected):raise ArithmeticError('Product lost alternating symmetry')
        return out
