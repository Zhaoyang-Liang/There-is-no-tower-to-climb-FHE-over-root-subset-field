"""Bounded reuse of immutable public-key spectra within one evaluator."""
from collections import OrderedDict
import ctypes
import math
import os
from pathlib import Path
import subprocess
import tempfile

import numpy as np
from native_crt import residues,reconstruct


def compile_keys(native):
    with tempfile.TemporaryDirectory(prefix='public-spectra-') as tmp:
        target=Path(tmp)/'libkeys.so'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-fPIC','-shared',
                        '-I',str(native),str(Path(__file__).with_name('cached_keys.cpp')),
                        '-o',str(target)],check=True)
        lib=ctypes.CDLL(str(target))
    arr=np.ctypeslib.ndpointer(dtype=np.uint64,flags=('C_CONTIGUOUS','ALIGNED'))
    header=[ctypes.c_int,ctypes.c_uint64,ctypes.c_uint64]
    lib.prepare_public.argtypes=header+[arr,ctypes.c_int,arr]
    lib.apply_public.argtypes=header+[arr,arr,ctypes.c_int,arr]
    lib.prepare_public.restype=lib.apply_public.restype=ctypes.c_int
    return lib


class KeyCache:
    def __init__(self,lib,limit=64<<20):
        self.lib=lib
        self.limit=limit
        self.entries=OrderedDict()
        self.size=0
        self.peak=0
        self.hits=self.misses=0

    def apply(self,ev,values,keys,M):
        if len(keys)!=len(values) or not keys:
            raise ValueError('Inconsistent key dimensions')
        if np.shape(values)!=(len(keys),ev.A.n) or any(key.metadata['n']!=ev.A.n for key in keys):
            raise ValueError('Mismatched ring dimension in switch')
        if ev.base<2 or M<2:
            raise ValueError('Invalid radix or modulus')
        if not np.any(values):
            return (np.zeros(ev.A.n,dtype=object),np.zeros(ev.A.n,dtype=object))
        A=ev.A
        m=A.m
        special=ev.ks_special_prime
        work=M*special
        # Fixed digit count so all outputs at this level share a spectrum.
        digits_per_key=0
        capacity=1
        # A balanced even radix needs care at the positive endpoint.
        largest_positive=(ev.base-1)//2
        while largest_positive*((capacity-1)//(ev.base-1)) < M//2:
            capacity*=ev.base
            digits_per_key+=1
            if digits_per_key>min(map(len,keys)):
                return None
        rows=len(keys)*digits_per_key
        bound=384*A.n*6*(ev.base//2)*(work//2)*rows
        product=1
        primes=[]
        while product<=2*bound:
            if len(primes)==len(A.schur.kernels):
                A.schur._new_kernel()
            prime=A.schur.kernels[len(primes)].q
            product*=prime
            primes.append(prime)
        shape=(len(primes),rows,2,math.comb(2*m,3))
        required=math.prod(shape)*8
        if required>self.limit:
            return None
        token=(tuple(key.path for key in keys),work,digits_per_key,tuple(primes))
        if token in self.entries:
            self.hits+=1
            self.entries.move_to_end(token)
            spectra=self.entries[token]
        else:
            self.misses+=1
            while self.size+required>self.limit:
                self.size-=self.entries.popitem(last=False)[1].nbytes
            spectra=np.empty(shape,dtype=np.uint64)
            key_rows=[key[j] for key in keys for j in range(digits_per_key)]
            public=residues(A.normalize(key_rows,work),primes)
            for t,p in enumerate(primes):
                if self.lib.prepare_public(m,p,A.schur.kernels[t].omega,public[t],rows,spectra[t]):
                    raise ArithmeticError('Failed to transform keys')
            self.entries[token]=spectra
            self.size+=required
            self.peak=max(self.peak,self.size)
        digits=[]
        for value in values:
            x=A.normalize(value,M)
            for _ in range(digits_per_key):
                digit=(x+ev.base//2)%ev.base-ev.base//2
                digits.append(A.to_schur(digit))
                x=(x-digit)//ev.base
            if np.any(x):
                raise ArithmeticError('Insufficient signed digits')
        digit_rns=residues(digits,primes)
        answer=np.empty((len(primes),2*A.n),dtype=np.uint64)
        for t,p in enumerate(primes):
            if self.lib.apply_public(m,p,A.schur.kernels[t].omega,digit_rns[t],spectra[t],rows,answer[t]):
                raise ArithmeticError('Public-key accumulation failure')
        ev.counts['keyswitch_rows']+=rows
        z=reconstruct(answer,primes,bound,work).reshape(2,A.n)
        z=A.normalize(A.from_schur(z),work)
        if special!=1:
            z=A.normalize((2*z+special)//(2*special),M)
        return z[0],z[1]
