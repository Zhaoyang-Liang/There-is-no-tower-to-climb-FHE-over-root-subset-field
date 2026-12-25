from native import *
from kernels import word
def both_lib():
    v=build_cpp(HERE/'paired.cpp')
    v.cube_rows.argtypes=[ctypes.c_int,word,word,arr,arr,ctypes.c_int,ctypes.c_int,arr,np.ctypeslib.ndpointer(dtype=np.float64,flags=('C_CONTIGUOUS','ALIGNED')),ctypes.c_int]
    return v


