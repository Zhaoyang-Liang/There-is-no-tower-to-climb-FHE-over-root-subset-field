"""Exact arbitrary-size coefficient products reconstructed from bounded NTT primes."""
from concurrent.futures import ThreadPoolExecutor
import os
import numpy as np
from sympy import isprime
from subset_ring import SubsetRing
from integer_basis import TensorBasisChange
from ntt_subset_ring import NTTSubsetRing

class CRTNTTRing(SubsetRing):
    def __init__(self,m,workers=1):
        super().__init__(m)
        if m>128:raise ValueError('Resource plan is only implemented through m=128')
        self.basis=TensorBasisChange(m);self.workers=workers;self.kernels=[]
        self.prime_bits=60 if os.environ.get('NTT_NATIVE64_LIB') else 30
        self.cursor=((1<<self.prime_bits)-2)//(2*m)*(2*m)+1
        self.one=np.asarray(self.one,dtype=object)
        # Safe uniform coefficient bound; not the tight observed structure constant.
        self.coefficient_bound=384*self.n*m**3
        self.last_info={}
        self.elementary_plans={}
        self._pool=None
        for r,entries in self.transitions.items():
            rows,cols,values=map(np.asarray,zip(*entries));order=np.argsort(rows,kind='stable')
            unique,starts=np.unique(rows[order],return_index=True)
            self.elementary_plans[r]=(unique,starts,cols[order],values[order].astype(object))

    def __getstate__(self):
        state=self.__dict__.copy();state['_pool']=None;return state

    def thread_pool(self):
        if self.workers>1 and self._pool is None:self._pool=ThreadPoolExecutor(max_workers=self.workers)
        return self._pool

    def normalize(self,x,q=None):
        x=np.asarray(x,dtype=object)
        return x if q is None else (x+q//2)%q-q//2

    def _new_kernel(self):
        while not isprime(self.cursor):self.cursor-=2*self.m
        p=int(self.cursor);self.cursor-=2*self.m;g=2
        while pow(pow(g,(p-1)//(2*self.m),p),self.m,p)==1:g+=1
        if self.prime_bits==60:
            from native_subset64 import NativeSubset64
            self.kernels.append(NativeSubset64(self.m,p,g,self.basis))
        else:self.kernels.append(NTTSubsetRing(self.m,p,g,self.basis))

    def elementary(self,x,r,q=None):
        rows,starts,cols,weights=self.elementary_plans[r]
        x=np.asarray(x,dtype=object);out=np.zeros(self.n,dtype=object)
        out[rows]=np.add.reduceat(weights*x[cols],starts)
        return self.normalize(out,q)

    def multiply(self,x,y,q=None):
        x=self.normalize(x,q);y=self.normalize(y,q)
        if not np.any(x) or not np.any(y):return np.zeros(self.n,dtype=object)
        for left,right in ((x,y),(y,x)):
            if not np.any(left[1:]):return self.normalize(int(left[0])*right,q)
        # ||reduced convolution||_inf <= 4^3 ||alternant(x)||_1 ||mono(y)||_inf.
        # Alternant duplicates each x coefficient six times with signs.
        mono_y=self.basis.to_monomial(y)
        return self.multiply_mixed(x,mono_y,q)

    def multiply_mixed(self,x,mono_y,q=None):
        """Schur x times monomial-coordinate y, returning Schur coordinates."""
        x=self.normalize(x,q);mono_y=self.normalize(mono_y,q)
        if not np.any(x) or not np.any(mono_y):return np.zeros(self.n,dtype=object)
        bound=384*sum(abs(int(v)) for v in x)*max(abs(int(v)) for v in mono_y)
        product=1;count=0
        while product<=2*bound:
            if count==len(self.kernels):self._new_kernel()
            product*=self.kernels[count].q;count+=1
        native=bool(os.environ.get('CRT_NATIVE_LIB'))
        if native:
            from native_crt import residues as bulk_residues,reconstruct
            primes=[self.kernels[i].q for i in range(count)]
            xx_all=bulk_residues(x,primes);yy_all=bulk_residues(mono_y,primes)
        def residue(i):
            kernel=self.kernels[i];p=kernel.q
            xx=xx_all[i] if native else np.fromiter((int(v)%p for v in x),dtype=np.int64,count=self.n)
            yy=yy_all[i] if native else np.fromiter((int(v)%p for v in mono_y),dtype=np.int64,count=self.n)
            return kernel.q,kernel.multiply_from_monomial(xx,yy)
        pool=self.thread_pool()
        residues=pool.map(residue,range(count)) if pool else map(residue,range(count))
        if native:
            value=reconstruct([r for p,r in residues],primes,bound,q)
            self.last_info=dict(primes=count,crt_bits=product.bit_length(),coefficient_bound_bits=bound.bit_length(),workers=self.workers,native_crt=True)
            return value
        value=np.zeros(self.n,dtype=object);modulus=1
        for p,r in residues:
            inverse=pow(modulus%p,-1,p)
            correction=((r.astype(object)-value%p)*inverse)%p
            value+=modulus*correction;modulus*=p
        value=np.asarray([int(v)-modulus if int(v)>modulus//2 else int(v) for v in value],dtype=object)
        if max(abs(int(v)) for v in value)>bound:raise ArithmeticError('CRT reconstruction exceeded proven bound')
        self.last_info=dict(primes=count,crt_bits=modulus.bit_length(),coefficient_bound_bits=bound.bit_length(),workers=self.workers)
        return self.normalize(value,q)

    def mult_matrix(self,x):
        return np.column_stack([self.multiply(x,np.eye(self.n,dtype=object)[j]) for j in range(self.n)])

    def sum_mixed_pairs(self,rows,bound,q):
        """Exact sums sum x_s*y0_m and sum x_s*y1_m, reconstructed once.

        bound is an integer bound before modular reduction, in Schur
        coordinates. Every input row is checked against its share of the
        384*||x||_1*||y||_inf convolution bound.
        """
        if self.prime_bits!=60:raise ValueError('Native packed 60-bit backend required')
        from native_subset64 import NativeAccumulator
        product=1;count=0
        while product<=2*bound:
            if count==len(self.kernels):self._new_kernel()
            product*=self.kernels[count].q;count+=1
        accumulators=[];pool=self.thread_pool()
        native=bool(os.environ.get('CRT_NATIVE_LIB'))
        if native:
            from native_crt import residues as bulk_residues,reconstruct
            primes=[self.kernels[i].q for i in range(count)]
        actual_bound=0;row_count=0
        try:
            for k in self.kernels[:count]:accumulators.append(NativeAccumulator(k))
            for x,y0,y1 in rows:
                actual_bound+=384*sum(abs(int(v)) for v in x)*max(max(abs(int(v)) for v in y0),max(abs(int(v)) for v in y1))
                if actual_bound>bound:raise ArithmeticError('Caller underestimated sum bound')
                if native:bulk=[bulk_residues(z,primes) for z in (x,y0,y1)]
                def add_row(i):
                    p=self.kernels[i].q
                    values=[v[i] for v in bulk] if native else [np.fromiter((int(v)%p for v in z),dtype=np.uint64,count=self.n) for z in (x,y0,y1)]
                    accumulators[i].add(*values)
                if pool:list(pool.map(add_row,range(count)))
                else:
                    for i in range(count):add_row(i)
                row_count+=1
            def finish(i):return self.kernels[i].q,accumulators[i].finish()
            residues=pool.map(finish,range(count)) if pool else map(finish,range(count))
            if native:
                outputs=[v for p,v in residues]
                values=tuple(reconstruct([v[j] for v in outputs],primes,actual_bound,q) if count else np.zeros(self.n,dtype=object) for j in range(2))
                self.last_info=dict(primes=count,crt_bits=product.bit_length(),rows=row_count,
                                    coefficient_bound_bits=bound.bit_length(),workers=self.workers,native_crt=True)
                return values
            values=[np.zeros(self.n,dtype=object) for _ in range(2)];modulus=1
            for p,outputs in residues:
                inverse=pow(modulus%p,-1,p)
                for value,r in zip(values,outputs):
                    correction=((r.astype(object)-value%p)*inverse)%p
                    value+=modulus*correction
                modulus*=p
            for j,value in enumerate(values):
                value=np.asarray([int(v)-modulus if int(v)>modulus//2 else int(v) for v in value],dtype=object)
                if max(abs(int(v)) for v in value)>actual_bound:raise ArithmeticError('Invalid accumulated CRT reconstruction')
                values[j]=self.normalize(value,q)
            self.last_info=dict(primes=count,crt_bits=modulus.bit_length(),rows=row_count,
                                coefficient_bound_bits=bound.bit_length(),workers=self.workers)
            return tuple(values)
        finally:
            for acc in accumulators:acc.close()
