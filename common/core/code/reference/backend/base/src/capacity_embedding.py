"""Matrix-free numerical embedding; exact ciphertext arithmetic lives elsewhere."""
import json
import numpy as np
from integer_basis import IntegerBasisChange
from staged_exterior import TensorExteriorPlan

class CapacityEmbedding:
    def __init__(self,A):
        self.A=A;m=A.m;self.plan=TensorExteriorPlan(m,3);self.change=IntegerBasisChange(m)
        zeta=np.exp((2*np.arange(m)+1)*1j*np.pi/m);self.roots=zeta.copy()
        for _ in range(100):self.roots=zeta*np.exp(np.log(2-self.roots)/m)
        self.V=self.roots[:,None]**np.arange(m);self.Vi=np.linalg.inv(self.V)
        self.delta=np.asarray([np.prod([self.roots[S[j]]-self.roots[S[i]] for i in range(3) for j in range(i+1,3)]) for S in A.subsets])
        rc=np.argmin(abs(self.roots[:,None]-self.roots.conj()[None,:]),axis=0)
        self.conjugate=np.asarray([A.index[tuple(sorted(rc[list(S)]))] for S in A.subsets])
        self.heads=np.flatnonzero(np.arange(A.n)<self.conjugate)
        if 2*len(self.heads)!=A.n:raise ValueError('Unexpected real embedding')

    def encode(self,slots,scale):
        c=np.asarray(self.change.to_monomial(self.plan.apply(np.asarray(slots)*self.delta,self.Vi)),dtype=complex)
        if max(abs(c.imag))>1e-8:raise ValueError('Encoding is not real')
        return np.asarray([int(round(float(v.real)*scale)) for v in c],dtype=object)

    def decode(self,coefficients,scale):
        return self.plan.apply(np.asarray(self.A.to_schur(coefficients),dtype=float)/scale,self.V)/self.delta

    def select_message_heads(self,maximum_row_norm=None):
        """Public Schur evaluation row norms, via 3 by 3 Gram determinants.

        This changes the independent message count, never the security ring
        dimension or the encrypted transform's workspace. It is selected before
        messages/noise are sampled; no measured error enters this rule.
        """
        if maximum_row_norm is None:return self.heads.copy()
        if not np.isfinite(maximum_row_norm) or maximum_row_norm<=0:raise ValueError('Invalid row norm threshold')
        indices=np.asarray(self.A.subsets);gram=self.V@self.V.conj().T
        determinants=np.linalg.det(gram[indices[:,:,None],indices[:,None,:]])
        if np.any(determinants.real<=0):raise ArithmeticError('Non-positive embedding Gram determinant')
        norms=np.sqrt(determinants.real)/abs(self.delta)
        pair_norms=np.maximum(norms,norms[self.conjugate])
        heads=self.heads[pair_norms[self.heads]<=maximum_row_norm]
        if not len(heads):raise ValueError('Public row norm threshold selects no messages')
        return heads

class WeightFile:
    def __init__(self,prefix):self.prefix=str(prefix)
    def __iter__(self):
        from public_integer_weights import array_parts,join_limbs,validate_range_audit
        with open(self.prefix+'.json') as f:info=json.load(f)
        parts=array_parts(info)
        if not validate_range_audit(info):raise OverflowError('Invalid public weight range audit')
        def load(part):return np.load(self.prefix+'-'+part+'.npy',mmap_mode='r',allow_pickle=False)
        if len(parts)==2:return iter((load('v'),load('w')))
        return iter((join_limbs(load('v'),load('v-high')),join_limbs(load('w'),load('w-high'))))
