"""Same integer order in monomial-symmetric coordinates, with exact basis maps.

Sampling, centering, digit decomposition and rescaling now use these coordinates.
Ring products and the root-swap map are transported through the integral maps.
No new field or subring is introduced.
"""
import numpy as np
from subset_ring import SubsetRing
from integer_basis import TensorBasisChange,IntegerBasisChange
from fast_phi import FastPhi


class MonomialRing(SubsetRing):
    def __init__(self,schur_ring):
        self.schur=schur_ring
        for key in ('m','n','subsets','index','partitions','transitions'):
            setattr(self,key,getattr(schur_ring,key))
        self.basis=TensorBasisChange(self.m);self.one=np.asarray(schur_ring.one,dtype=object)
        self._root_swap_schur=FastPhi(schur_ring)
        degree_basis=IntegerBasisChange(self.m)
        self.coefficient_bound=schur_ring.coefficient_bound*36*degree_basis.max_row_sum
        self.build_info=dict(getattr(schur_ring,'build_info',{}),coordinate_basis='monomial symmetric')

    def normalize(self,x,q=None):
        x=np.asarray(x,dtype=object)
        return x if q is None else (x+q//2)%q-q//2

    def to_schur(self,x):
        x=np.asarray(x,dtype=object)
        if x.ndim==1:return self.basis.to_schur(x)
        return np.asarray([self.basis.to_schur(row) for row in x],dtype=object)

    def from_schur(self,x):
        x=np.asarray(x,dtype=object)
        if x.ndim==1:return self.basis.to_monomial(x)
        return np.asarray([self.basis.to_monomial(row) for row in x],dtype=object)

    def multiply(self,x,y,q=None):
        x=self.normalize(x,q);y=self.normalize(y,q)
        if not np.any(x) or not np.any(y):return np.zeros(self.n,dtype=object)
        for left,right in ((x,y),(y,x)):
            if not np.any(left[1:]):return self.normalize(int(left[0])*right,q)
        if hasattr(self.schur,'multiply_mixed'):
            z=self.schur.multiply_mixed(self.to_schur(x),y,q)
        else:z=self.schur.multiply(self.to_schur(x),self.to_schur(y),q)
        return self.normalize(self.from_schur(z),q)

    def elementary(self,x,r,q=None):
        return self.normalize(self.from_schur(self.schur.elementary(self.to_schur(x),r,q)),q)

    def root_swap(self,x):return self.from_schur(self._root_swap_schur(self.to_schur(x)))

    def mult_matrix(self,x):
        eye=np.eye(self.n,dtype=object)
        return np.column_stack([self.multiply(x,col) for col in eye])
