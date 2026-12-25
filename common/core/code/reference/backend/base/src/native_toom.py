"""Chunked GMP scalar arithmetic for existing exact Toom evaluation/interpolation."""
import ctypes,os
import numpy as np
_library=None

def library():
    global _library
    if _library is None:
        lib=ctypes.CDLL(os.environ['TOOM_NATIVE_LIB']);byte=ctypes.c_void_p;integer=ctypes.c_int
        lib.toom_evaluate.argtypes=[byte,byte,integer,integer,byte,integer,integer,byte,integer]
        lib.toom_evaluate.restype=integer
        lib.toom_interpolate.argtypes=[byte,byte,integer,integer,integer,integer,byte,integer]
        lib.toom_interpolate.restype=integer;_library=lib
    return _library

def transform(values,q,points=None,first=None,chunk=128):
    values=np.asarray(values,dtype=object);shape=values.shape;flat=values.reshape(shape[0],-1)
    nout=len(points) if points is not None else shape[0]
    out=np.empty((nout,flat.shape[1]),dtype=object);width=(int(q).bit_length()+8)//8
    qbytes=int(q).to_bytes(width,'little');lib=library()
    pp=np.asarray(points,dtype=np.int64) if points is not None else None
    for begin in range(0,flat.shape[1],chunk):
        block=flat[:,begin:begin+chunk];columns=block.shape[1]
        raw=b''.join(int(v).to_bytes(width,'little',signed=True) for v in block.ravel())
        output=ctypes.create_string_buffer(nout*columns*width)
        if pp is not None:
            status=lib.toom_evaluate(raw,output,shape[0],columns,pp.ctypes.data,len(pp),width,qbytes,width)
        else:status=lib.toom_interpolate(raw,output,shape[0],columns,int(first),width,qbytes,width)
        if status:raise ArithmeticError('Native Toom status %d'%status)
        data=output.raw
        # NumPy 1.20 on the cluster does not support object fromiter.
        result=np.asarray([int.from_bytes(data[j:j+width],'little',signed=True) for j in range(0,len(data),width)],dtype=object)
        out[:,begin:begin+columns]=result.reshape(nout,columns)
    return out.reshape((nout,)+shape[1:])
