"""Exact 60-bit-prime subset ring kernel, with no floating-point operations."""
import ctypes,os
import numpy as np
_library=None
def library():
    global _library
    if _library is None:
        _library=ctypes.CDLL(os.environ['NTT_NATIVE64_LIB'])
        ptr=ctypes.POINTER(ctypes.c_uint64)
        _library.subset_mul64.argtypes=[ptr]*3+[ctypes.c_int,ctypes.c_uint64,ctypes.c_uint64]
        _library.subset_mul64.restype=ctypes.c_int
        if hasattr(_library,'subset_acc_create'):
            _library.subset_acc_create.argtypes=[ctypes.c_int,ctypes.c_uint64,ctypes.c_uint64]
            _library.subset_acc_create.restype=ctypes.c_void_p
            _library.subset_acc_free.argtypes=[ctypes.c_void_p];_library.subset_acc_free.restype=None
            _library.subset_acc_add.argtypes=[ctypes.c_void_p]+[ptr]*3;_library.subset_acc_add.restype=ctypes.c_int
            _library.subset_acc_finish.argtypes=[ctypes.c_void_p]+[ptr]*2;_library.subset_acc_finish.restype=ctypes.c_int
    return _library

def pointer(a):return a.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))

class NativeAccumulator:
    def __init__(self,kernel):
        self.kernel=kernel;self.lib=library()
        self.handle=self.lib.subset_acc_create(kernel.m,kernel.q,kernel.omega)
        if not self.handle:raise ArithmeticError('Invalid native accumulator parameters')
    def add(self,x,y0,y1):
        arrays=[np.ascontiguousarray(v,dtype=np.uint64) for v in (x,y0,y1)]
        if any(v.shape!=(self.kernel.n,) for v in arrays):raise ValueError('Accumulator shape')
        status=self.lib.subset_acc_add(self.handle,*[pointer(v) for v in arrays])
        if status:raise ArithmeticError('Native accumulator add: %d'%status)
    def finish(self):
        out=[np.empty(self.kernel.n,dtype=np.uint64) for _ in range(2)]
        status=self.lib.subset_acc_finish(self.handle,*[pointer(v) for v in out])
        if status:raise ArithmeticError('Native accumulator finish: %d'%status)
        return tuple(v.astype(np.int64) for v in out)
    def close(self):
        if self.handle:self.lib.subset_acc_free(self.handle);self.handle=None

class NativeSubset64:
    def __init__(self,m,p,g,basis):
        self.m=m;self.q=p;self.n=basis.n;self.omega=pow(g,(p-1)//(2*m),p)
    def multiply_from_monomial(self,x,mono):
        lib=library()
        x=np.ascontiguousarray(x,dtype=np.uint64);mono=np.ascontiguousarray(mono,dtype=np.uint64)
        if x.shape!=(self.n,) or mono.shape!=(self.n,):raise ValueError('Wrong coefficient vector shape')
        out=np.empty(self.n,dtype=np.uint64);ptr=lambda a:a.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))
        status=lib.subset_mul64(ptr(x),ptr(mono),ptr(out),self.m,self.q,self.omega)
        if status:raise ArithmeticError('Native 64-bit ring kernel error %d'%status)
        return out.astype(np.int64)
