"""Sparse public transform compilation; complex128 diagnostics, no N*N array.

Interpolation uses full-root Vandermonde interpolation followed by monic
cubic division. Ciphertext arithmetic remains exact and is outside this file.
Floating-point residuals are measurements, not certified interval bounds.
"""
import itertools,math
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from scipy.sparse import coo_matrix,csr_matrix
from edge_compiler import packing
from staged_exterior import StagedExterior,TensorExteriorPlan
from public_root_precision import inverse_root_vandermonde


def sparse_stage_blocks(plan,U,a):
    _,source=packing(plan,a);_,dest=packing(plan,a+1)
    extended=U.dtype.itemsize>np.dtype(np.complex128).itemsize
    N=len(plan.sets[plan.k]);entries={}
    norm=np.sqrt(np.longdouble((a+1)*(plan.k-a))) if extended else math.sqrt((a+1)*(plan.k-a))
    for I in plan.sets[a+1]:
        for J in plan.sets[plan.k-a-1]:
            ol,os=dest[I,J]
            for r,i in enumerate(I):
                I0=I[:r]+I[r+1:]
                for j in range(plan.m):
                    if j in J:continue
                    J0=tuple(sorted(J+(j,)));il,ins=source[I0,J0]
                    rows,cols,values=entries.setdefault((ol,il),([],[],[]))
                    rows.append(os);cols.append(ins)
                    values.append((-1)**(a-r+sum(h<j for h in J))*U[i,j]/norm)
    return {key:coo_matrix((v,(r,c)),shape=(N,N)).tocsr() for key,(r,c,v) in entries.items()}


def real_sparse(G,conjugate):
    G=G.tocsr();bar=G[conjugate,:][:,conjugate].conjugate()
    return (G+bar)*.5,(G-bar)/(2j)


def sparse_transform_circuit(m,roots,conjugate,direction):
    if direction not in ('forward','backward'):raise ValueError(direction)
    plan=StagedExterior(m,3);S=np.asarray(plan.sets[3]);N=len(S)
    extended=np.asarray(roots).dtype.itemsize>np.dtype(np.complex128).itemsize
    rootm=np.sqrt(np.longdouble(m)) if extended else math.sqrt(m)
    V=roots[:,None]**np.arange(m)/rootm
    U=(inverse_root_vandermonde(roots)*rootm if extended else np.linalg.inv(V)) if direction=='forward' else V
    z=roots[S];delta=(z[:,1]-z[:,0])*(z[:,2]-z[:,0])*(z[:,2]-z[:,1])/rootm**3
    I=np.where(np.arange(N)<conjugate,1j,-1j)
    row=lambda G,d:G.multiply(np.asarray(d)[:,None]).tocsr()
    col=lambda G,d:G.multiply(np.asarray(d)[None,:]).tocsr()
    stages=[]
    for a in range(3):
        raw=sparse_stage_blocks(plan,U,a);blocks={}
        def add(ol,il,G):
            G=G.tocsr();G.eliminate_zeros()
            if not G.nnz:return
            key=(ol,il);blocks[key]=blocks[key]+G if key in blocks else G
        for (ol,il),G in raw.items():
            if direction=='forward' and a==0:G=col(G,delta)
            if direction=='backward' and a==2:G=row(G,1/delta)
            gp,gm=real_sparse(G,conjugate)
            if direction=='forward' and a==0:
                add(2*ol,0,gp);add(2*ol+1,0,gm)
            elif direction=='forward' and a==2:
                add(0,2*il,gp+row(gm,I));add(0,2*il+1,-gm+row(gp,I))
                add(1,2*il,gp-row(gm,I));add(1,2*il+1,-gm-row(gp,I))
            elif direction=='backward' and a==0:
                add(2*ol,0,(gp+col(gm,I))*.5);add(2*ol,1,(gp-col(gm,I))*.5)
                add(2*ol+1,0,(gm-col(gp,I))*.5);add(2*ol+1,1,(gm+col(gp,I))*.5)
            elif direction=='backward' and a==2:
                add(0,2*il,gp);add(0,2*il+1,-gm)
            else:
                add(2*ol,2*il,gp);add(2*ol,2*il+1,-gm)
                add(2*ol+1,2*il,gm);add(2*ol+1,2*il+1,gp)
        stages.append(blocks)
    return stages


class SparseEdgeCompiler:
    def __init__(self,m,roots,conjugate,q,batch=8,workers=1):
        self.m=m;self.S=np.asarray(list(itertools.combinations(range(m),3)))
        self.n=len(self.S);self.L=m-3;self.d=3*self.L;self.q=int(q);self.batch=batch
        self.workers=workers;self._pool=None
        self.roots=np.asarray(roots);self.conjugate=np.asarray(conjugate)
        self.dtype=np.result_type(self.roots.dtype,np.complex128)
        self.extended=self.dtype.itemsize>np.dtype(np.complex128).itemsize
        self.V=self.roots[:,None]**np.arange(m)
        if self.extended:
            # Column j is (f(X)/(X-r_j))/f'(r_j), f=X^m-X+2.
            self.Vi=inverse_root_vandermonde(self.roots)
        else:self.Vi=np.linalg.inv(self.V)
        self.tensor=TensorExteriorPlan(m,3)
        z=self.roots[self.S]
        self.delta=(z[:,1]-z[:,0])*(z[:,2]-z[:,0])*(z[:,2]-z[:,1])
        self.e=[None,z.sum(axis=1),z[:,0]*z[:,1]+z[:,0]*z[:,2]+z[:,1]*z[:,2],np.prod(z,axis=1)]
        self.Vu=z[:,:,None]**np.arange(3)
        if self.extended:
            self.iVu=np.empty_like(self.Vu)
            for j in range(3):
                other=[i for i in range(3) if i!=j];a,b=z[:,other[0]],z[:,other[1]]
                denominator=(z[:,j]-a)*(z[:,j]-b)
                self.iVu[:,0,j]=a*b/denominator;self.iVu[:,1,j]=-(a+b)/denominator;self.iVu[:,2,j]=1/denominator
        else:self.iVu=np.linalg.inv(self.Vu)
        self.g=np.prod(self.roots[None,:,None]-z[:,None,:],axis=2)
        complement=[np.setdiff1d(np.arange(m),s,assume_unique=True) for s in self.S]
        self.complement=np.asarray(complement)
        lookup={tuple(s):i for i,s in enumerate(self.S)}
        self.neighbors=np.empty((self.n,3,self.L),dtype=np.int64)
        for s,S in enumerate(self.S):
            for a,u in enumerate(S):
                for b,v in enumerate(self.complement[s]):
                    self.neighbors[s,a,b]=lookup[tuple(sorted([x for x in S if x!=u]+[v]))]

    def tensor_apply(self,values,U):
        values=np.asarray(values);single=values.ndim==1
        if single:values=values[:,None]
        out=np.empty_like(values,dtype=self.dtype)
        def evaluate_batch(begin):
            v=values[:,begin:begin+self.batch];t=np.zeros((self.m,)*3+(v.shape[1],),dtype=self.dtype)
            weight=np.sign(self.tensor.weights) if self.extended else self.tensor.weights
            t[self.tensor.coords]=v[self.tensor.sources]*weight[:,None]
            for axis in range(3):t=np.moveaxis(np.tensordot(U,t,axes=(1,axis)),0,axis)
            return begin,t[self.tensor.subsets]*(1 if self.extended else math.sqrt(6))
        starts=range(0,values.shape[1],self.batch)
        if self.workers>1 and len(starts)>1:
            if self._pool is None:self._pool=ThreadPoolExecutor(max_workers=self.workers)
            results=self._pool.map(evaluate_batch,starts)
        else:results=map(evaluate_batch,starts)
        for begin,result in results:out[:,begin:begin+self.batch]=result
        return out[:,0] if single else out

    def decode(self,z):
        z=np.asarray(z)
        return self.tensor_apply(z*self.delta if z.ndim==1 else z*self.delta[:,None],self.Vi)

    def encode(self,c):
        c=np.asarray(c);out=self.tensor_apply(c,self.V)
        return out/self.delta if c.ndim==1 else out/self.delta[:,None]

    def interpolate(self,G):
        G=G.tocsr();N=self.n
        if G.shape!=(N,N):raise ValueError('Wrong shape')
        difference=G-G[self.conjugate,:][:,self.conjugate].conjugate()
        real_residual=float(max(abs(difference.data),default=0))
        if real_residual>1e-8:raise ValueError('Map is not real in the legal embedding space')
        rowids=np.broadcast_to(np.arange(N)[:,None,None],self.neighbors.shape)
        K=np.asarray(G[rowids.ravel(),self.neighbors.ravel()]).reshape(self.neighbors.shape)
        diag=G.diagonal()
        supported=coo_matrix((K.ravel(),(rowids.ravel(),self.neighbors.ravel())),shape=(N,N)).tocsr()
        supported.setdiag(diag)
        outside=G-supported
        if max(abs(outside.data),default=0)>1e-10:raise ValueError('Non-Johnson support')
        # First interpolate in the selected root u.
        D=np.einsum('nai,nib->nab',self.iVu,K)
        extended=np.zeros((N,3,self.m),self.dtype)
        for i in range(3):extended[np.arange(N)[:,None],i,self.complement]=D[:,i,:]
        extended*=self.g[:,None,:]
        coefficients=extended@self.Vi.T
        quot=np.zeros((N,3,self.L),self.dtype)
        for j in range(self.m-1,2,-1):
            c=coefficients[:,:,j].copy();quot[:,:,j-3]=c;coefficients[:,:,j]=0
            for r in (1,2,3):coefficients[:,:,j-r]+=(-1)**(r+1)*self.e[r][:,None]*c
        remainder=float(np.max(abs(coefficients[:,:,:3])))
        vc=self.decode(diag);wc=self.decode(quot.reshape(N,self.d))
        imaginary=float(max(np.max(abs(vc.imag)),np.max(abs(wc.imag))))
        return vc.real,wc.T.real,dict(real_residual=real_residual,division_remainder=remainder,
                                   interpolation_imaginary=imaginary)

    def rounding_residual(self,G,actual_diag,actual_slots,chunk_rows=128):
        """Same rowwise audit without the N*L*L root-power workspace."""
        if type(chunk_rows) is not int or chunk_rows<1:raise ValueError('Positive audit chunk size required')
        G=G.tocsr();coeff=actual_slots.reshape(self.n,3,self.L)
        residual=abs(actual_diag-G.diagonal())
        for begin in range(0,self.n,chunk_rows):
            end=min(begin+chunk_rows,self.n)
            vv=self.roots[self.complement[begin:end]][:,:,None]**np.arange(self.L)
            values=np.einsum('nai,nij,nbj->nab',self.Vu[begin:end],coeff[begin:end],vv)
            neighbors=self.neighbors[begin:end]
            rows=np.broadcast_to(np.arange(begin,end)[:,None,None],neighbors.shape)
            target=np.asarray(G[rows.ravel(),neighbors.ravel()]).reshape(values.shape)
            residual[begin:end]+=np.sum(abs(values-target),axis=(1,2))
        return residual

    def compile(self,G,rounding_basis='schur',return_basis='schur',allow_wide=False):
        if return_basis not in ('schur','monomial'):raise ValueError(return_basis)
        if return_basis=='monomial' and rounding_basis!='monomial':raise ValueError('Monomial return requires monomial rounding')
        v,w,audit=self.interpolate(G)
        if rounding_basis=='monomial':
            from integer_basis import BatchedMonomialBasis
            if not hasattr(self,'monomial_basis'):self.monomial_basis=BatchedMonomialBasis(self.m)
            coefficients=self.monomial_basis.to_monomial_columns(np.column_stack((v,w.T)))
            # One mantissa bit of margin; also preserve the existing signed
            # int64 bound for the exact sparse inverse basis map.
            precision_limit=1<<np.finfo(coefficients.dtype).nmant
            integer_limit=((1<<62)-1)//self.monomial_basis.inverse_row_bound
            rounding_limit=min(precision_limit,integer_limit)
            peak=np.max(abs(coefficients))*self.q
            if peak>=rounding_limit and not allow_wide:
                raise ValueError('Public monomial weights exceed safe rounding range: %.6g >= %d'%(float(peak),rounding_limit))
            if peak>=rounding_limit:
                if return_basis!='monomial':raise ValueError('Wide encoding requires monomial output')
                from public_integer_weights import split_rounded,RADIX
                rounded,high,range_audit=split_rounded(coefficients*self.q,self.monomial_basis.inverse_row_bound)
                audit.update(range_audit)
                # Each sparse integer basis change is exact and guarded. The
                # subsequent embedding is a numerical audit, as in int64 mode.
                schur_low=self.monomial_basis.to_schur_columns(rounded)
                schur_high=self.monomial_basis.to_schur_columns(high)
                schur=schur_high.astype(coefficients.dtype)*RADIX+schur_low.astype(coefficients.dtype)
            else:
                rounded=np.rint(coefficients*self.q).astype(np.int64)
                audit.update(rounding_integer_limit=int(rounding_limit),integer_encoding='int64')
                schur=self.monomial_basis.to_schur_columns(rounded)
            audit.update(maximum_scaled_public_coefficient=float(peak))
            vi,wi=schur[:,0],schur[:,1:].T
        elif rounding_basis=='schur':
        # Diagnostic precision guard: round only integer magnitudes exactly representable in binary64.
            if max(np.max(abs(v)),np.max(abs(w)))*self.q>=2**52:
                raise ValueError('Public weights exceed the complex128 rounding range; use higher precision')
            vi=np.rint(v*self.q).astype(np.int64);wi=np.rint(w*self.q).astype(np.int64)
        else:raise ValueError(rounding_basis)
        if audit.get('integer_encoding')=='signed-radix32-two-limb-v1':
            # Keep low limbs through the transforms instead of first rounding
            # a large reconstructed Schur coefficient to floating point.
            actual_diag=(self.encode(schur_high[:,0])*RADIX+self.encode(schur_low[:,0]))/self.q
            actual_slots=(self.encode(schur_high[:,1:])*RADIX+self.encode(schur_low[:,1:]))/self.q
        else:
            actual_diag=self.encode(vi)/self.q;actual_slots=self.encode(wi.T)/self.q
        residual=self.rounding_residual(G,actual_diag,actual_slots)
        audit.update(rounding_matrix_infinity=float(max(residual)),floating_point_audit=True,rounding_basis=rounding_basis,
                     interval_certified=False,weight_entries=int(vi.size+wi.size),arithmetic_dtype=str(self.dtype),residual_audit_chunk_rows=128)
        if return_basis=='monomial':
            if audit.get('integer_encoding')=='signed-radix32-two-limb-v1':
                return {'v':rounded[:,0],'w':rounded[:,1:].T,'v-high':high[:,0],'w-high':high[:,1:].T},audit
            return (rounded[:,0],rounded[:,1:].T),audit
        return (vi,wi),audit
