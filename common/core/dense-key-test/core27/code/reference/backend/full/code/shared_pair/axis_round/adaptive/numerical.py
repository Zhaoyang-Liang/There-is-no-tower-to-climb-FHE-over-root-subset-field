from base import *
from math import comb,prod
from giant import product_sum
from key_cache import KeyCache


def compile_fast():
    lib=build_cpp(HERE/'fast.cpp')
    lib.tensor_block.argtypes=[integer,arr,arr,integer,arr,integer,integer,arr]
    lib.switch_block.argtypes=[integer,arr,arr,integer,arr,arr,integer,integer,arr,integer]
    return lib


def dispatch(ev,ps,fun,limit=None):
    n=len(ps)
    p=np.asarray(ps,dtype=np.uint64)
    w=np.asarray([ev.A.schur.kernels[j].omega for j in range(n)],dtype=np.uint64)
    workers=min(limit or ev.threads,ev.threads,max(1,n//2))
    def block(i):
        j=i*n//workers
        rc=fun(p[j:],w[j:],j,(i+1)*n//workers-j)
        if rc:raise ArithmeticError(('Block transform failed',rc))
    ev.parallel(block,workers)


def relinearize(ev,rows,M):
    A=ev.A
    k=len(rows)
    P=ev.ks_special_prime
    work=M*P
    D=ev.base
    capacity=0
    l=0
    while capacity<M//2:capacity=capacity*D+(D-1)//2;l+=1
    if l>len(ev.sq):raise ArithmeticError('Insufficient square key')
    bound=384*A.n*6*(D//2)*(work//2)*l
    ps=ensure_primes(A,bound)
    shape=(len(ps),l,2,comb(2*A.m,3))
    needed=prod(shape)*8
    cache=ev.cache
    token=((ev.sq.path,),work,l,tuple(ps))
    if needed>cache.limit:
        return np.array([ev.switch([v],[ev.sq],M) for v in rows],dtype=object)
    if token not in cache.entries:
        while cache.size+needed>cache.limit:
            cache.size-=cache.entries.popitem(last=False)[1].nbytes
        spec=np.empty(shape,dtype=np.uint64)
        keys=residues(A.normalize([ev.sq[j] for j in range(l)],work),ps)
        def init(j):
            if cache.lib.prepare_public(A.m,ps[j],A.schur.kernels[j].omega,keys[j],l,spec[j]):
                raise ArithmeticError('Square key')
        ev.parallel(init,len(ps))
        cache.entries[token]=spec
        cache.size+=needed
        cache.peak=max(cache.peak,cache.size)
        cache.misses+=1
    else:
        spec=cache.entries[token]
        cache.entries.move_to_end(token)
        cache.hits+=1
    x=A.normalize(rows,M)
    out=[]
    for _ in range(l):
        shifted=x+D//2
        carry,digit=shifted//D,shifted%D
        out.append(digit-D//2)
        x=carry
    if np.any(x):raise ArithmeticError('Nonzero top carry')
    digits=residues(ev.schur(np.asarray(out,dtype=object)),ps)
    result=np.empty((len(ps),2*k*A.n),dtype=np.uint64)
    dispatch(ev,ps,lambda p,w,j,n:ev.fast.switch_block(A.m,p,w,n,spec[j:],digits[j:],l,k,result[j:],1),getattr(ev,"eval_workers",None))
    ev.counts['keyswitch_rows']+=l*sum(bool(np.any(row)) for row in rows)
    z=reconstruct(result,ps,bound,work).reshape(k,2,A.n)
    z=A.normalize(A.from_schur(z.reshape(2*k,A.n)),work).reshape(k,2,A.n)
    return A.normalize((2*z+P)//(2*P),M)


class Numerical:
    def product_batch(self,terms,pair=False):
        if not terms or (pair and len(terms)!=1):raise ValueError('product shape')
        M=min(min(x.modulus,y.modulus) for x,y in terms)
        A=self.A
        mode=2 if pair else int(all(x is y for x,y in terms))
        data=[]
        bound=0
        for x,y in terms:
            if x.modulus%M or y.modulus%M:raise ArithmeticError('Incompatible levels')
            a=A.normalize([x.c0,x.c1],M)
            b=a if mode==1 else A.normalize([y.c0,y.c1],M)
            data.extend(a)
            if mode!=1:data.extend(b)
            size=lambda z:max(abs(int(t)) for t in z.flat)
            u,v=size(a),size(b)
            bound+=36*64*2*A.n*(u*u+v*v if pair else u*v)
        ps=ensure_primes(A,max(1,bound))
        data=residues(data,ps)
        k=2 if pair else 1
        z=np.empty((len(ps),3*k*A.n),dtype=np.uint64)
        dispatch(self,ps,lambda p,w,j,n:self.fast.tensor_block(A.m,p,w,n,data[j:],len(terms),mode,z[j:]),getattr(self,"eval_workers",None))
        z=A.normalize(A.from_schur(reconstruct(z,ps,max(1,bound),M).reshape(k*3,A.n)),M).reshape(k,3,A.n)
        switch=relinearize(self,z[:,2],M)
        result=A.normalize(z[:,:2]+switch,M)
        self.counts['mult']+=2 if pair else len(terms)
        return [self.rescale(runner.Cipher(x,y,M)) for x,y in result]
