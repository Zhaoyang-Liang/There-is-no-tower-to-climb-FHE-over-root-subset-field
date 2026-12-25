"""An optional public-only conversion of the existing square key.
The old input, level K, gadget and secret function are unchanged. Project
the two key components to a product T >= 2^guard P K, using one nearest
rounding per coefficient. No conversion is written to disk.
"""
import math,numpy as np
from kernels import ensure_primes
from forward129 import check

def levels(op,bits):
    check(16<=bits<=64,'projection margin')
    out={}
    for K in set(op.L):
        W=K*op.ev.ks_special_prime
        check(int(op.ev.sq.metadata['modulus'])%W==0,'square key modulus')
        factors=ensure_primes(op.A,W<<(bits-1))
        T=math.prod(factors)
        check(T>=W<<bits and T%2==1,'projection width')
        out[K]=(T,factors)
    return out

def project(op,K,d,ps):
    key=op.ev.sq
    width=int(key.metadata['width']);T,_=op.projection[K]
    W=K*op.ev.ks_special_prime
    count=2*d*op.N
    raw=op.engine.raw[key.path][:count*width].reshape(count,width)
    # The wire form is unsigned little endian. Ensure a zero sign bit
    # before using the generic signed-word rational map. A wrap by W
    # before projection changes the result by an exact multiple of T.
    new=8*(width//8+1)
    a=np.zeros((count,new),np.uint8);a[:,:width]=raw
    v=op.linear([(1,a.view(np.uint64))],T,num=T,den=W)
    if getattr(op.engine.opt,'expanded_relin',False):
        # Deliberately slow independent integer oracle used on the small ring.
        from words import unpacked
        check(op.A.m==8,'expanded relinearization control size')
        ref=[(int.from_bytes(x.tobytes(),'little')%W) for x in raw]
        ref=[((x*T+W//2)//W+T//2)%T-T//2 for x in ref]
        check(np.array_equal(ref,unpacked(v)),'projected key coefficients')
    return op.rns(v,ps).reshape(len(ps),d,2,op.N)

def plan(op,K,d):
    T,ps=op.projection[K]
    if op.expanded:
        bound=384*op.N*6*(op.ev.base//2)*(T//2)*d
        return d,bound,ensure_primes(op.A,bound)
    return d,T//2,ps


def certified(op,z,K,d):
    T=op.projection[K][0]
    # Twice the infinity-norm bound for the projection residual in
    # monomial coordinates, before the K/T scaling. Includes all rows.
    b=384*op.N*6*(op.ev.base//2)*d*op.convert.row_sum
    return round_guard(op,z,K,T,b)

def round_guard(op,z,K,T,b):
    import ctypes as ct
    from words import extent
    v=np.ascontiguousarray(z)
    out=np.empty(v.shape[:-1]+(extent(K),),np.uint64)
    fn=op.lib.rs_project_round
    fn.argtypes=[ct.c_int]*3+[ct.c_void_p]*2+[ct.c_char_p]*3
    fn.restype=ct.c_int
    rc=fn(v.size//v.shape[-1],out.shape[-1],v.shape[-1],v.ctypes.data,out.ctypes.data,
          str(K).encode(),str(T).encode(),str(b).encode())
    check(rc in (0,8),'projected rounding error %d'%rc)
    return out if rc==0 else None

