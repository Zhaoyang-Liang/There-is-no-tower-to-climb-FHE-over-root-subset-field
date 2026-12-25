"""One-output exact weighted trace with the existing trace-key basis."""
import ctypes
import os
from pathlib import Path
import subprocess
import tempfile

import numpy as np
from diagnostic_bootstrap import Cipher
from native_crt import residues, reconstruct


def compile_kernel(triangle=False):
    src=Path(__file__).with_name('triangular.cpp' if triangle else 'edge.cpp')
    with tempfile.TemporaryDirectory(prefix='shared-roots-') as tmp:
        target=Path(tmp)/'libedge.so'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-fPIC','-shared',
                        str(src),'-o',str(target)],check=True)
        lib=ctypes.CDLL(str(target))
    arr=np.ctypeslib.ndpointer(dtype=np.uint64,flags=('C_CONTIGUOUS','ALIGNED'))
    if triangle:
        lib.trace_edges=lib.trace_triangle
    lib.trace_edges.argtypes=[ctypes.c_int,ctypes.c_uint64,ctypes.c_uint64,
                              arr,arr,ctypes.c_int,arr]
    lib.trace_edges.restype=ctypes.c_int
    return lib


def trace_sum(lib,A,weights,components,modulus):
    """weights in Schur coordinates, inputs in monomial symmetric coordinates."""
    m,N=A.m,A.n
    d=3*(m-3)
    count=len(weights)
    if not count or len(components)!=count or modulus<2 or not 8<=m<=64 or m&(m-1):
        raise ValueError('Unsupported dimensions or modulus')
    if any(np.shape(w)!=(d,N) for w in weights) or any(np.shape(c)!=(2,N) for c in components):
        raise ValueError('Wrong trace input shapes')
    # Integer l1 bound. Each variable reduces by X^m=X-2. The total degree
    # of any monomial after the trace moment is below 8(m-1).
    bound=0
    for w,c in zip(weights,components):
        weight_norm=sum(abs(int(t)) for t in w.flat)
        input_norm=max(sum(abs(int(t)) for t in z) for z in c)
        bound+=108*(m+3)*3**8*weight_norm*input_norm
    if not bound:
        return np.zeros((d+1,N),dtype=object),0
    ring=A.schur
    product=1
    primes=[]
    while product<=2*bound:
        if len(ring.kernels)==len(primes):
            ring._new_kernel()
        p=ring.kernels[len(primes)].q
        primes.append(p)
        product*=p
    result=np.empty((len(primes),(d+1)*N),dtype=np.uint64)
    # Stream one prime at a time for larger tensors. The small-fixture path
    # batches conversion to avoid repeating Python integer serialization.
    batch=max(1,min(len(primes),(32<<20)//(8*count*(d+2)*N)))
    for start in range(0,len(primes),batch):
        group=primes[start:start+batch]
        ww=residues(weights,group)
        cc=residues(components,group)
        for j,p in enumerate(group):
            index=start+j
            status=lib.trace_edges(m,p,ring.kernels[index].omega,ww[j],cc[j],count,result[index])
            if status:
                raise ArithmeticError(f'Shared-pair trace failure {status}')
    return reconstruct(result,primes,bound,modulus).reshape(d+1,N),len(primes)


def partial(lib,ev,inputs,weights):
    A=ev.A
    if len(inputs)!=len(weights) or not inputs:
        raise ValueError('Missing source ciphertexts or weights')
    M=inputs[0].modulus
    if any(c.modulus!=M for c in inputs):
        raise ValueError('Unequal moduli')
    schur=[A.to_schur(w) for v,w in weights]
    components=[(c.c0,c.c1) for c in inputs]
    traces,primes=trace_sum(lib,A,schur,components,M)
    mono=A.normalize(A.from_schur(traces),M)
    z0=mono[0].copy()
    z1=np.zeros(A.n,dtype=object)
    for c,(v,_) in zip(inputs,weights):
        z0+=A.multiply(v,c.c0,M)
        z1+=A.multiply(v,c.c1,M)
    return Cipher(A.normalize(z0,M),A.normalize(z1,M),M),mono[1:],primes
