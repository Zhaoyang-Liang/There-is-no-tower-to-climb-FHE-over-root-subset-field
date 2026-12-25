"""Stream one key tile across independent outputs, with one CRT per output."""
import ctypes
import math
import os
from pathlib import Path
import subprocess
import tempfile
import numpy as np
from native_crt import residues,reconstruct


def compile_batch(native):
    with tempfile.TemporaryDirectory(prefix='stream-keys-') as tmp:
        target=Path(tmp)/'libbatch.so'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-fPIC','-shared',
                        '-I',str(native),str(Path(__file__).with_name('batch_keys.cpp')),
                        '-o',str(target)],check=True)
        lib=ctypes.CDLL(str(target))
    arr=np.ctypeslib.ndpointer(dtype=np.uint64,flags=('C_CONTIGUOUS','ALIGNED'))
    header=[ctypes.c_int,ctypes.c_uint64,ctypes.c_uint64]
    lib.switch_rows.argtypes=header+[arr,arr,ctypes.c_int,ctypes.c_int,arr]
    lib.switch_finish.argtypes=header+[arr,ctypes.c_int,arr]
    lib.switch_rows.restype=lib.switch_finish.restype=ctypes.c_int
    return lib


def batch_switch(lib,ev,values,keys,M,tile=8):
    A=ev.A
    n=A.n
    outputs=len(values)
    if not outputs or not keys or tile<1 or not 8<=A.m<=64 or A.m&(A.m-1):
        raise ValueError('Bad batch or ring size')
    if any(np.shape(v)!=(len(keys),n) for v in values) or any(k.metadata['n']!=n for k in keys):
        raise ValueError('Inconsistent switch dimensions')
    base=ev.base
    special=ev.ks_special_prime
    work=M*special
    if base<3 or M<2 or special<1:
        raise ValueError('Invalid modulus or digit base')
    digits=0
    largest=0
    while largest<M//2:
        largest=largest*base+(base-1)//2
        digits+=1
    if digits>min(map(len,keys)):
        raise ValueError('Insufficient key rows')
    bound=384*n*6*(base//2)*(work//2)*len(keys)*digits
    primes=[]
    product=1
    while product<=2*bound:
        if len(primes)==len(A.schur.kernels):
            A.schur._new_kernel()
        prime=A.schur.kernels[len(primes)].q
        primes.append(prime)
        product*=prime
    state=np.zeros((len(primes),outputs,2,math.comb(2*A.m,3)),dtype=np.uint64)
    # A tile covers selected trace directions, each with its signed digits.
    for start in range(0,len(keys),tile):
        chunk=keys[start:start+tile]
        rows=len(chunk)*digits
        public=A.normalize([key[j] for key in chunk for j in range(digits)],work)
        public_rns=residues(public,primes)
        packed=np.empty((rows,outputs,n),dtype=object)
        for k in range(len(chunk)):
            x=A.normalize([v[start+k] for v in values],M)
            for j in range(digits):
                digit=(x+base//2)%base-base//2
                x=(x-digit)//base
                packed[k*digits+j]=A.to_schur(digit)
            if np.any(x):
                raise ArithmeticError('Overflow in signed digits')
        digit_rns=residues(packed,primes)
        for t,p in enumerate(primes):
            if lib.switch_rows(A.m,p,A.schur.kernels[t].omega,public_rns[t],digit_rns[t],
                               rows,outputs,state[t]):
                raise ArithmeticError('Key tile failure')
        del packed,public,public_rns,digit_rns
    result=np.empty((len(primes),outputs*2*n),dtype=np.uint64)
    for t,p in enumerate(primes):
        if lib.switch_finish(A.m,p,A.schur.kernels[t].omega,state[t],outputs,result[t]):
            raise ArithmeticError('Inverse transform failed')
    z=reconstruct(result,primes,bound,work).reshape(2*outputs,n)
    z=A.normalize(A.from_schur(z),work)
    if special!=1:
        z=A.normalize((2*z+special)//(2*special),M)
    ev.counts['keyswitch_rows']+=outputs*len(keys)*digits
    return z.reshape(outputs,2,n),dict(outputs=outputs,rows=len(keys)*digits,
             primes=len(primes),state_bytes=state.nbytes,directions_per_tile=tile)
