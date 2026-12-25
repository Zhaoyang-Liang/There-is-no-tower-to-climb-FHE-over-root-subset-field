"""Integral Schur / monomial-symmetric basis changes for the rectangular k=3 order."""
import itertools
import numpy as np

class IntegerBasisChange:
    def __init__(self,m):
        self.m=m
        self.subsets=np.asarray(list(itertools.combinations(range(m),3)))
        self.partitions=np.column_stack((self.subsets[:,2]-2,self.subsets[:,1]-1,self.subsets[:,0]))
        self.n=len(self.subsets);self.blocks=[];degrees=self.partitions.sum(axis=1)
        self.max_row_sum=0
        for degree in range(int(degrees.max())+1):
            ids=np.asarray(sorted(np.flatnonzero(degrees==degree),key=lambda j:tuple(-self.partitions[j])))
            L=self.partitions[ids];total=L[:,0]+L[:,1]
            upper=np.minimum(L[:,0,None],total[None,:]-L[:,2,None])
            lower=np.maximum(np.maximum(L[:,1,None],total[None,:]-L[:,1,None]),np.maximum(L[None,:,0],L[None,:,1]))
            K=np.maximum(0,upper-lower+1).astype(np.int64)
            assert np.all(np.diag(K)==1) and not np.any(np.tril(K,-1))
            self.max_row_sum=max(self.max_row_sum,int(K.sum(axis=0).max()),int(K.sum(axis=1).max()))
            self.blocks.append((ids,K))

    def to_monomial(self,c,q=None):
        if q is None:
            c=np.asarray(c,dtype=object);out=np.zeros(self.n,dtype=object)
        else:
            if self.max_row_sum*q>=1<<62:raise OverflowError('Basis-change int64 bound')
            c=np.asarray(c,dtype=np.int64)%q;out=np.zeros(self.n,dtype=np.int64)
        for ids,K in self.blocks:
            v=K.T@c[ids];out[ids]=v if q is None else v%q
        return out

    def to_schur(self,c,q=None):
        dtype=object if q is None else np.int64
        if q is not None and self.max_row_sum*q>=1<<62:raise OverflowError('Basis-change int64 bound')
        c=np.asarray(c,dtype=dtype);out=np.zeros(self.n,dtype=dtype)
        if q is not None:c=c%q
        for ids,K in self.blocks:
            v=c[ids].copy()
            for j in range(len(ids)):
                v[j]-=K[:j,j]@v[:j]
                if q is not None:v[j]%=q
            out[ids]=v
        return out


class TensorBasisChange:
    """Same integral basis maps using multiplication/division by Vandermonde."""
    def __init__(self,m):
        self.m=m
        self.subsets=np.asarray(list(itertools.combinations(range(m),3)))
        self.partitions=np.column_stack((self.subsets[:,2]-2,self.subsets[:,1]-1,self.subsets[:,0]))
        self.n=len(self.subsets)
        self.perms=list(itertools.permutations(range(3)))
        self.sign=[(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)) for p in self.perms]
        self.sources=np.tile(np.arange(self.n),6)
        self.altcoords=tuple(np.concatenate([self.subsets[:,p] for p in self.perms]).T)
        self.monocoords=tuple(np.concatenate([self.partitions[:,p] for p in self.perms]).T)
        self.altsigns=np.repeat(np.asarray(self.sign,dtype=np.int64),self.n)

    def _divide(self,a,i,j,q):
        y=np.moveaxis(a,j,-1).copy();out=np.zeros_like(y)
        for degree in range(self.m-1,0,-1):
            coefficient=y[...,degree].copy()
            edge=[slice(None)]*2;edge[i]=-1
            if np.any(coefficient[tuple(edge)]):raise ArithmeticError('Synthetic division overflow')
            out[...,degree-1]=coefficient
            shifted=np.roll(coefficient,1,axis=i);edge[i]=0;shifted[tuple(edge)]=0
            y[...,degree-1]+=shifted
            if q is not None:y[...,degree-1]%=q
        if np.any(y[...,0]):raise ArithmeticError('Vandermonde division was not exact')
        return np.moveaxis(out,-1,j)

    def to_monomial(self,c,q=None):
        dtype=object if q is None else np.int64
        c=np.asarray(c,dtype=dtype)
        if q is not None:c=c%q
        a=np.zeros((self.m,)*3,dtype=dtype)
        a[self.altcoords]=c[self.sources]*self.altsigns
        if q is not None:a%=q
        for i,j in ((0,1),(0,2),(1,2)):a=self._divide(a,i,j,q)
        return a[tuple(self.partitions.T)].copy()

    def to_schur(self,c,q=None):
        dtype=object if q is None else np.int64
        c=np.asarray(c,dtype=dtype)
        if q is not None:c=c%q
        a=np.zeros((self.m,)*3,dtype=dtype);a[self.monocoords]=c[self.sources]
        out=np.zeros_like(a)
        for p,sign in zip(self.perms,self.sign):
            dest=tuple(slice(t,self.m) for t in p);source=tuple(slice(0,self.m-t) for t in p)
            out[dest]+=sign*a[source]
            if q is not None:out[dest]%=q
        return out[tuple(self.subsets.T)].copy()


class BatchedMonomialBasis(IntegerBasisChange):
    """Batched floating-point Schur->monomial; sparse exact inverse basis map."""
    def __init__(self,m):
        super().__init__(m)
        from scipy.sparse import coo_matrix
        lookup={tuple(s):i for i,s in enumerate(self.subsets)}
        rows=[];cols=[];values=[]
        for p in itertools.permutations(range(3)):
            sign=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
            a=self.subsets-np.asarray(p)
            valid=np.flatnonzero(np.all((a>=0)&(a<=m-3),axis=1))
            for r in valid:
                lam=sorted(a[r],reverse=True)
                c=lookup[(lam[2],lam[1]+1,lam[0]+2)]
                rows.append(r);cols.append(c);values.append(sign)
        self.inverse_sparse=coo_matrix((np.asarray(values,np.int64),(rows,cols)),shape=(self.n,self.n)).tocsr()
        self.inverse_sparse.eliminate_zeros()
        self.inverse_row_bound=int(np.max(abs(self.inverse_sparse).sum(axis=1)))

    def to_monomial_columns(self,c):
        c=np.asarray(c);out=np.empty_like(c)
        for ids,K in self.blocks:out[ids]=K.T@c[ids]
        return out

    def to_schur_columns(self,c):
        c=np.asarray(c)
        if c.dtype==np.int64 and int(np.max(abs(c)))*self.inverse_row_bound>=2**62:
            raise OverflowError('Sparse inverse basis int64 bound')
        return self.inverse_sparse@c

