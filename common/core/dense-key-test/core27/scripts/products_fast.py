"""Exact CRT-to-Schur-to-monomial path. Reuse the reference's range tests.
All wide-word basis arithmetic is Go, with a signed-representability guard.
"""
import ctypes as c
import math,time,sys,os
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import runtime
import numpy as np
import native_crt,products122,relin122
from kernels import build_cpp
from kernel_adapter import change,local
@lru_cache(None)
def go():
    name=os.getenv('RS_ARITH_LIBRARY','librsarith.so')
    if Path(name).name!=name or not name.startswith('librsarith.') or not name.endswith('.so'):raise ValueError('arithmetic library name')
    lib=c.CDLL(str(local/'bin'/name))
    lib.rs_basis.argtypes=[c.c_int]*5+[c.c_void_p];lib.rs_basis.restype=c.c_int
    return lib
@lru_cache(None)
def parallel_crt():
    # Preserve all checks in the authors' native implementation. Each task
    # receives a strided column range, so that every CRT factor is present.
    s=(runtime.BACKEND/'base/native/crt_gmp.cpp').read_text()
    s=change(s,'uint8_t*output,int width){','uint8_t*output,int width,size_t stride){')
    s=s.replace('residues[j*n+i]','residues[j*stride+i]')
    assert s.count('residues[j*stride+i]')==2
    with TemporaryDirectory() as d:
        f=Path(d)/'strided_crt.cpp';f.write_text(s)
        lib=build_cpp(f,gmp=True)
    lib.crt_reconstruct.argtypes=native_crt.library().crt_reconstruct.argtypes+[c.c_size_t]
    return lib

class Packed:
    def __init__(self,ev,use_go=False):
        self.ev=ev
        self.slow=ev.A.from_schur
        self.lib=go()
        self.go_crt=use_go
        if use_go:
            self.lib.rs_crt.argtypes=[c.c_int]*3+[c.c_void_p]*3+[c.c_char_p]*2
            self.lib.rs_crt.restype=c.c_int
        else:self.crt=parallel_crt()
        A=ev.A
        if sys.byteorder!='little':raise ValueError('requires little-endian host')
        # A.coefficient_bound = 36 * A.schur.coefficient_bound * max_row_sum.
        self.row_sum=int(A.coefficient_bound//(36*A.schur.coefficient_bound))
        assert 1<=self.row_sum and self.lib.rs_basis(A.m,A.n,0,1,0,None)==0
    def reconstruct(self,values,primes,bound,q):
        primes=np.ascontiguousarray(primes,dtype=np.uint64)
        values=np.ascontiguousarray(values,dtype=np.uint64)
        if values.ndim!=2 or values.shape[0]!=len(primes):raise ValueError('CRT matrix')
        if bound<0 or q<2 or math.prod(map(int,primes))<=2*bound:raise ValueError('CRT bound')
        # Every centered Schur coefficient lies in [-floor(q/2),floor(q/2)].
        # The signed endpoint below also covers the even-modulus negative tie.
        q=int(q);bits=((q//2)*self.row_sum).bit_length()+1
        w=(bits+63)//64
        if w>64:raise OverflowError('too wide')
        b=int(bound).to_bytes(max(1,(int(bound).bit_length()+7)//8),'little')
        qb=q.to_bytes((q.bit_length()+7)//8,'little')
        size=values.shape[1]
        raw=np.empty((size,w),np.uint64)
        if self.go_crt:
            rc=self.lib.rs_crt(size,w,len(primes),values.ctypes.data,raw.ctypes.data,primes.ctypes.data,
                               str(int(bound)).encode(),str(q).encode())
            if rc:raise ArithmeticError(f'Go CRT {rc}')
            return raw.view('V%d'%(8*w)).reshape(size)
        count=min(max(1,size//4096),self.ev.threads)
        def run(i):
            start=i*size//count;stop=(i+1)*size//count
            rc=self.crt.crt_reconstruct(values.ctypes.data+8*start,stop-start,primes.ctypes.data,len(primes),
                               b,len(b),qb,len(qb),raw.ctypes.data+8*w*start,8*w,size)
            if rc:raise ArithmeticError(f'CRT {rc}')
        self.ev.parallel(run,count)
        return raw.view('V%d'%(8*w)).reshape(size)
    def from_schur(self,x):
        if not isinstance(x,np.ndarray) or x.dtype.kind!='V':return self.slow(x)
        A=self.ev.A
        width=x.dtype.itemsize
        if x.shape[-1]!=A.n or not x.flags.c_contiguous or width%8 or not x.flags.writeable:raise ValueError('invalid packed input')
        rc=self.lib.rs_basis(A.m,A.n,x.size//A.n,width//8,0,x.ctypes.data)
        if rc:raise ArithmeticError(f'Go solve {rc}')
        raw=x.tobytes()
        return np.asarray([int.from_bytes(raw[i:i+width],'little',signed=True) for i in range(0,len(raw),width)],dtype=object).reshape(x.shape)
def active(ev):
    adapter=Packed(ev)
    ev.A.from_schur=adapter.from_schur
    products122.reconstruct=relin122.reconstruct=adapter.reconstruct
    return adapter
def configure(variant,op,lib,default,timers):
    if variant not in ('packed','cubes'):raise ValueError(variant)
    from product_probe import counter
    adapter=Packed(op.ev)
    extra={'reconstruct':counter(timers,adapter.reconstruct,'reconstruct')}
    if variant=='cubes':
        from kernel_adapter import cube_products
        lib=cube_products()
        extra.update(cache=lib,fast=lib)
    return products122.Products(op,lib),counter(timers,adapter.from_schur,'from_schur'),extra
