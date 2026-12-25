"""Private builds of the arithmetic kernels in temporary directories."""
import ctypes
import hashlib,platform
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from optimized import REF,runner,OptimizedEvaluator
from native_crt import residues,reconstruct

arr=np.ctypeslib.ndpointer(dtype=np.uint64,flags=('C_CONTIGUOUS','ALIGNED'))
integer=ctypes.c_int
word=ctypes.c_uint64
header=[integer,word,word]


def build_cpp(name,gmp=False,flags=()):
    args=[os.environ.get('CXX','c++'),'-std=c++17','-O3','-fPIC','-shared',
          *flags,'-I',str(REF/'native'),str(HERE/name)]
    if gmp:
        for prefix in [Path(os.environ.get('GMP_PREFIX','/opt/homebrew/opt/gmp')),Path(sys.prefix)]:
            if (prefix/'include/gmp.h').exists():
                args.extend(['-I',str(prefix/'include'),'-L',str(prefix/'lib'),'-Wl,-rpath,'+str(prefix/'lib')])
                break
        args.append('-lgmp')
    # Cache compilation only; never cache secret data or ciphertext operations.
    root=REF.parent
    h=hashlib.sha256()
    for f in sorted(root.rglob('*')):
        if f.suffix in ('.cpp','.hpp','.h','.inc'):
            h.update(str(f.relative_to(root)).encode());h.update(f.read_bytes())
    h.update((HERE/name).read_bytes())
    h.update(repr(([x for x in args if x!=str(HERE/name)],platform.platform(),platform.machine())).encode())
    cache=root.parent/'.build-cache';cache.mkdir(exist_ok=True)
    target=cache/(h.hexdigest()+'.so')
    if not target.exists():
        with tempfile.TemporaryDirectory(prefix='kernel-',dir=cache) as tmp:
            binary=Path(tmp)/'kernel.so'
            subprocess.run([*args,'-o',str(binary)],check=True)
            os.replace(binary,target)
    return ctypes.CDLL(str(target))


def ensure_primes(A,bound):
    primes=[]
    product=1
    while product<=2*bound:
        if len(primes)==len(A.schur.kernels):
            A.schur._new_kernel()
        prime=A.schur.kernels[len(primes)].q
        product*=prime
        primes.append(prime)
    return primes


def native_env():
    for name,lib in [('NTT_NATIVE64_LIB','libfull'),('TOOM_NATIVE_LIB','libtoom'),('CRT_NATIVE_LIB','libcrt')]:
        os.environ[name]=str(REF/'native'/(lib+('.dylib' if sys.platform=='darwin' else '.so')))


def compile_window(recover=True):
    lib=build_cpp('window.cpp',flags=() if recover else ('-DFULL_SLICES',))
    indices=np.ctypeslib.ndpointer(dtype=np.int32,flags=('C_CONTIGUOUS','ALIGNED'))
    lib.trace_window.argtypes=header+[arr,integer,arr,integer,integer,indices,integer,integer,integer,arr]
    lib.trace_window.restype=integer
    lib.trace_direct.argtypes=header+[arr,integer,arr,integer,integer,indices,integer,integer,arr,
                                    arr,integer,indices,integer,arr]
    lib.trace_direct.restype=integer
    return lib
