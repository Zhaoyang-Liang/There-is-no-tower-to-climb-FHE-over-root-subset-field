from common import HERE,REF
from kernels import build_cpp,arr,integer,header
import numpy as np
idx=np.ctypeslib.ndpointer(dtype=np.int32,flags=('C_CONTIGUOUS','ALIGNED'))


def compile_stream():
    lib=build_cpp(HERE/'stream.cpp')
    lib.run_bank.argtypes=header+[arr,integer,arr,integer,integer,idx,integer,integer,integer,arr,arr,
                                  arr,integer,idx,integer,arr]
    lib.run_bank.restype=integer
    lib.read_tail.argtypes=header+[arr,arr,integer,integer,integer,integer,arr]
    lib.read_tail.restype=integer
    return lib


def aux_words(m):
    return 2*m**3+m*(m-1)*(m-3)
