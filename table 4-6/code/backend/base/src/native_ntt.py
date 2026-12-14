"""Optional exact native NTT; the NumPy implementation remains the reference."""
import ctypes
import os
import numpy as np

_library=None
def available():return bool(os.environ.get('NTT_NATIVE_LIB'))

def transform(data,side,prime,omega,inverse=False):
    global _library
    if _library is None:
        _library=ctypes.CDLL(os.environ['NTT_NATIVE_LIB'])
        _library.ntt3.argtypes=[ctypes.POINTER(ctypes.c_uint32),ctypes.c_int,
                               ctypes.c_uint32,ctypes.c_uint32,ctypes.c_int]
        _library.ntt3.restype=ctypes.c_int
    out=np.array(data,dtype=np.uint32,order='C',copy=True)
    if out.shape!=(side,side,side):raise ValueError('Wrong NTT shape')
    if np.max(out)>=prime:raise ValueError('NTT input must be reduced')
    status=_library.ntt3(out.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                         side,prime,omega,int(inverse))
    if status:raise ArithmeticError('Native NTT error %d'%status)
    return out.astype(np.int64)
