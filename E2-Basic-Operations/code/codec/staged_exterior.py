"""Normalized partial exterior powers. Public complex arithmetic, NOT ciphertexts.

State a is indexed by (I,J), |I|=a, |J|=k-a; I and J MAY overlap.
The streamed implementation uses dense m-point matrix products, not a fast
Vandermonde oracle. Timings therefore do not certify asymptotic FHE bounds.
"""
from itertools import combinations, permutations
from math import comb, factorial, sqrt
import numpy as np


class StagedExterior:
    def __init__(self, m, k):
        if not 0 < k <= m:
            raise ValueError("Require 0 < k <= m")
        self.m, self.k = m, k
        self.sets = [list(combinations(range(m), r)) for r in range(k + 1)]
        self.indices = [{s: j for j, s in enumerate(S)} for S in self.sets]
        self.plans = []
        for a in range(k):
            # Gather x[I, J' union {j}], including insertion sign.
            Jsmall = self.sets[k-a-1]
            gather = np.zeros((len(Jsmall), m), dtype=np.int64)
            sign = np.zeros_like(gather, dtype=np.int8)
            for b, J in enumerate(Jsmall):
                for j in range(m):
                    if j not in J:
                        gather[b,j] = self.indices[k-a][tuple(sorted(J+(j,)))]
                        sign[b,j] = (-1)**sum(h<j for h in J)
            remove = np.empty((a+1,len(self.sets[a+1])),dtype=np.int64)
            picked = np.empty_like(remove)
            for c,I in enumerate(self.sets[a+1]):
                for r,i in enumerate(I):
                    remove[r,c]=self.indices[a][I[:r]+I[r+1:]]
                    picked[r,c]=i
            self.plans.append((gather,sign,remove,picked))

    def stage(self, x, U, a, normalize=True):
        """Apply C_a(U), allowing arbitrary (including erroneous) input states."""
        m,k=self.m,self.k
        x=np.asarray(x).reshape(len(self.sets[a]),len(self.sets[k-a]))
        gather,sign,remove,picked=self.plans[a]
        fibers=x[:,gather]*sign[None,:,:]
        transformed=(fibers.reshape(-1,m)@np.asarray(U).T).reshape(fibers.shape)
        out=np.zeros((len(self.sets[a+1]),len(self.sets[k-a-1])),dtype=transformed.dtype)
        for r in range(a+1):
            out+=(-1)**(a-r)*transformed[remove[r],:,picked[r]]
        if normalize:
            out=out/sqrt((a+1)*(k-a))
        return out

    def apply(self, x, U, injections=None, normalize=True,retain_states=False):
        state=np.asarray(x).reshape(1,-1)
        states=[]
        for a in range(self.k):
            state=self.stage(state,U,a,normalize=normalize)
            if injections is not None:
                state=state+injections[a]
            if retain_states:states.append(state)
        return state[:,0],states

    def counts(self):
        m,k=self.m,self.k
        dims=[comb(m,a)*comb(m,k-a) for a in range(k+1)]
        return dict(state_dimensions=dims,peak_state_entries=max(dims),
                    full_tensor_entries=m**k,
                    formal_labels=[comb(k,a)**2 for a in range(k+1)],
                    total_fiber_entries=m*comb(2*m,k-1),
                    note="state counts exclude work buffers, plans, and ciphertext storage")


def tensor_exterior(x,U,k):
    """Old full tensor reference; unit-norm antisymmetric embedding at input."""
    m=len(U)
    tensor=np.zeros((m,)*k,dtype=complex)
    subsets=list(combinations(range(m),k))
    for value,S in zip(x,subsets):
        for p in permutations(range(k)):
            sign=(-1)**sum(p[i]>p[j] for i in range(k) for j in range(i+1,k))
            tensor[tuple(S[i] for i in p)]=sign*value/sqrt(factorial(k))
    for a in range(k):
        tensor=np.moveaxis(np.tensordot(U,tensor,axes=(1,a)),0,a)
    return np.asarray([tensor[S]*sqrt(factorial(k)) for S in subsets])


class TensorExteriorPlan:
    """Vectorized endpoint implementation to avoid a Python-loop straw baseline."""
    def __init__(self,m,k):
        self.m,self.k=m,k
        subsets=np.array(list(combinations(range(m),k)),dtype=np.int64)
        self.subsets=tuple(subsets.T)
        coords=[];sources=[];weights=[]
        for p in permutations(range(k)):
            coords.append(subsets[:,p])
            sources.append(np.arange(len(subsets),dtype=np.int64))
            sign=(-1)**sum(p[i]>p[j] for i in range(k) for j in range(i+1,k))
            weights.append(np.full(len(subsets),sign/sqrt(factorial(k))))
        self.coords=tuple(np.concatenate(coords).T)
        self.sources=np.concatenate(sources);self.weights=np.concatenate(weights)

    def apply(self,x,U):
        tensor=np.zeros((self.m,)*self.k,dtype=complex)
        tensor[self.coords]=np.asarray(x)[self.sources]*self.weights
        for a in range(self.k):
            tensor=np.moveaxis(np.tensordot(U,tensor,axes=(1,a)),0,a)
        return tensor[self.subsets]*sqrt(factorial(self.k))


def compound(U,k):
    S=list(combinations(range(len(U)),k))
    return np.array([[np.linalg.det(U[np.ix_(I,J)]) for J in S] for I in S])


def completion(values,m,k):
    S=set(values)
    for j in range(m):
        if len(S)==k:break
        S.add(j)
    return frozenset(S)
