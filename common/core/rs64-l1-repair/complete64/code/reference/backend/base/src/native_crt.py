"""Optional GMP bulk integer/NTT residue conversion with a checked CRT bound."""
import ctypes,os,math
import numpy as np
_lib=None

def library():
    global _lib
    if _lib is None:
        p=ctypes.c_void_p;s=ctypes.c_size_t;i=ctypes.c_int
        _lib=ctypes.CDLL(os.environ['CRT_NATIVE_LIB'])
        _lib.crt_residues.argtypes=[p,i,s,p,s,p];_lib.crt_residues.restype=i
        _lib.crt_reconstruct.argtypes=[p,s,p,s,p,i,p,i,p,i];_lib.crt_reconstruct.restype=i
    return _lib

def residues(values,primes):
    values=np.asarray(values,dtype=object).ravel();primes=np.ascontiguousarray(primes,dtype=np.uint64)
    width=(max(abs(int(v)).bit_length() for v in values)+8)//8
    raw=b''.join(int(v).to_bytes(width,'little',signed=True) for v in values)
    output=np.empty((len(primes),len(values)),dtype=np.uint64)
    status=library().crt_residues(raw,width,len(values),primes.ctypes.data,len(primes),output.ctypes.data)
    if status:raise ArithmeticError('Native residue conversion status %d'%status)
    return output

def reconstruct(values,primes,bound,q=None):
    primes=np.ascontiguousarray(primes,dtype=np.uint64);values=np.ascontiguousarray(values,dtype=np.uint64)
    if values.ndim!=2 or values.shape[0]!=len(primes):raise ValueError('CRT matrix shape')
    if bound<0 or (q is not None and q<2):raise ValueError('CRT bound or modulus')
    modulus=math.prod(int(p) for p in primes)
    if modulus<=2*bound:raise ValueError('Insufficient CRT product')
    target=modulus if q is None else int(q);width=(target.bit_length()+8)//8
    b=int(bound).to_bytes(max(1,(int(bound).bit_length()+7)//8),'little')
    qq=(0 if q is None else int(q));qb=qq.to_bytes(max(1,(qq.bit_length()+7)//8),'little')
    out=ctypes.create_string_buffer(values.shape[1]*width)
    status=library().crt_reconstruct(values.ctypes.data,values.shape[1],primes.ctypes.data,len(primes),b,len(b),qb,len(qb),out,width)
    if status:raise ArithmeticError('Native CRT reconstruction status %d'%status)
    raw=out.raw
    return np.asarray([int.from_bytes(raw[i:i+width],'little',signed=True) for i in range(0,len(raw),width)],dtype=object)
