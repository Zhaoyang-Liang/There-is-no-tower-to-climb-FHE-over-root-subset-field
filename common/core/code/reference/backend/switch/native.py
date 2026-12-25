from axis import *
import ctypes,mmap
from kernels import build_cpp,arr
from pathlib import Path
HERE=Path(__file__).resolve().parent
def native():
    lib=build_cpp(HERE/'packed.cpp',gmp=True)
    lib.rows_native.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.c_size_t,ctypes.c_char_p,arr,ctypes.c_int,arr,ctypes.c_size_t,ctypes.c_size_t]
    lib.rows_native.restype=ctypes.c_int
    return lib


fields=['init','key_pack','key_transform','key_gather','digit_pack','digit_transform','product_accumulate']
def convert(lib,raw,width,work,ps,parallel,workers=4):
    p=np.ascontiguousarray(ps,dtype=np.uint64)
    v=np.frombuffer(raw,dtype=np.uint8)
    check(v.size%width==0,'key length')
    n=v.size//width
    out=np.empty((len(p),n),dtype=np.uint64)
    def block(i):
        rc=lib.rows_native(v.ctypes.data,width,n,str(work).encode(),p,len(p),out,n*i//workers,n*(i+1)//workers)
        check(not rc,'native status '+str(rc))
    parallel(block,workers)
    return out
def load(lib,key,rows,work,ps,parallel):
    h=key.metadata
    check(0<rows<=len(key) and int(h['modulus'])%work==0 and h['byteorder']=='little','bad key metadata')
    count=h['width']*2*h['n']
    with Path(key.path).with_suffix('.bin').open('rb') as f:
        check(os.fstat(f.fileno()).st_size==count*len(key),'size')
        raw=f.read(count*rows)
    check(len(raw)==count*rows,'short read')
    return convert(lib,raw,h['width'],work,ps,parallel)


