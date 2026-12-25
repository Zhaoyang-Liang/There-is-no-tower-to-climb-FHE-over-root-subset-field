"""Read-only extended-precision embedding for private error diagnostics.

The production TensorExteriorPlan initializes a complex128 tensor. Merely
passing extended roots to that plan does not preserve extended input precision.
This implementation uses exact antisymmetric signs at both endpoints, avoiding
the double-precision1/sqrt(6) normalization as well. No ciphertext operation,
public map, key or compiled integer weight is changed.
"""
import numpy as np
from capacity_embedding import CapacityEmbedding
from public_root_precision import extended_roots,inverse_root_vandermonde


class ExtendedExteriorPlan:
    def __init__(self,template):self.template=template
    def apply(self,x,U):
        p=self.template
        tensor=np.zeros((p.m,)*p.k,dtype=np.clongdouble)
        tensor[p.coords]=np.asarray(x,dtype=np.clongdouble)[p.sources]*np.sign(p.weights)
        for axis in range(p.k):
            tensor=np.moveaxis(np.tensordot(np.asarray(U,dtype=np.clongdouble),tensor,axes=(1,axis)),0,axis)
        return tensor[p.subsets]


class ExtendedCapacityEmbedding(CapacityEmbedding):
    def __init__(self,A):
        super().__init__(A)
        self.roots=extended_roots(A.m)
        self.V=self.roots[:,None]**np.arange(A.m)
        self.Vi=inverse_root_vandermonde(self.roots)
        z=self.roots[np.asarray(A.subsets)]
        self.delta=(z[:,1]-z[:,0])*(z[:,2]-z[:,0])*(z[:,2]-z[:,1])
        self.plan=ExtendedExteriorPlan(self.plan)
    def decode(self,coefficients,scale):
        exact=self.A.to_schur(coefficients)
        # Decimal parsing avoids any intermediate conversion through float64.
        normalized=np.asarray([np.longdouble(str(int(v))) for v in exact])/np.longdouble(str(scale))
        return self.plan.apply(normalized,self.V)/self.delta
    def encode(self,*args,**kwargs):
        raise RuntimeError('Diagnostic embedding is read-only; it must not change encryption')
