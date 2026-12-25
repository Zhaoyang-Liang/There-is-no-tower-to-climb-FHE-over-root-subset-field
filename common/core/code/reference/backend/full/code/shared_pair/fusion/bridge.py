"""State for streamable key switching. Moment order is b-major then a."""
import ctypes
import math
import numpy as np
from kernels import build_cpp,integer,arr,ensure_primes,residues,reconstruct


def compile_bridge():
    lib=build_cpp('bridge.cpp',gmp=True)
    lib.to_digits.argtypes=[integer,arr,integer,integer,integer,integer,arr,integer,
                            arr,integer,integer]+[ctypes.c_char_p]*3+[arr]
    lib.to_digits.restype=integer
    lib.to_digits_block.argtypes=lib.to_digits.argtypes+[integer,integer]
    lib.to_digits_block.restype=integer
    lib.two_wide.argtypes=lib.to_digits_block.argtypes
    lib.two_wide.restype=integer
    return lib


class Sink:
    def __init__(self,ev,M,outputs,*,magnitude=None):
        self.ev=ev
        self.M=M
        self.outputs=outputs
        self.work=M*ev.ks_special_prime
        A=ev.A
        base=ev.base
        if base<3 or M<2 or not outputs or len(ev.ek)!=ev.B.d or any(k.metadata['n']!=A.n for k in ev.ek):
            raise ValueError('Invalid switch inputs')
        self.digits=0
        largest=0
        target=M//2 if magnitude is None else max(1,min(M//2,magnitude))
        while largest<target:
            largest=largest*base+(base-1)//2
            self.digits+=1
        if self.digits>min(map(len,ev.ek)):
            raise ValueError('Insufficient key rows')
        self.bound=384*A.n*6*(base//2)*(self.work//2)*ev.B.d*self.digits
        self.primes=ensure_primes(A,self.bound)
        self.state=np.zeros((len(self.primes),outputs,2,math.comb(2*A.m,3)),dtype=np.uint64)
        self.seen=set()
        self.peak_digits=0

    def accept(self,traces,offset,ids,primes,bound):
        ev=self.ev
        A=ev.A
        count=len(ids)
        if traces.ndim!=4 or traces.shape[:2]!=(len(primes),self.outputs) or traces.shape[3]!=A.n:
            raise ValueError('Wrong moment dimensions')
        if not count or min(ids)<0 or max(ids)>=ev.B.d or self.seen.intersection(ids) or len(set(ids))!=count:
            raise ValueError('Repeated or invalid direction')
        rows=count*self.digits
        digits=np.empty((len(self.primes),rows,self.outputs,A.n),dtype=np.uint64)
        self.peak_digits=max(self.peak_digits,digits.nbytes)
        args=[str(int(x)).encode() for x in (self.M,ev.base,bound)]
        rc=ev.bridge.to_digits(A.m,traces,self.outputs,traces.shape[2],offset,count,
                               np.asarray(primes,dtype=np.uint64),len(primes),
                               np.asarray(self.primes,dtype=np.uint64),len(self.primes),self.digits,
                               *args,digits)
        if rc:
            raise ArithmeticError(f'CRT to balanced digit conversion failed ({rc})')
        key_rows=[ev.ek[i][j] for i in ids for j in range(self.digits)]
        public=residues(A.normalize(key_rows,self.work),self.primes)
        for t,p in enumerate(self.primes):
            if ev.batch_lib.switch_rows(A.m,p,A.schur.kernels[t].omega,public[t],digits[t],
                                        rows,self.outputs,self.state[t]):
                raise ArithmeticError('Key tile failure')
        self.seen.update(ids)

    def finish(self):
        ev=self.ev
        A=ev.A
        if len(self.seen)!=ev.B.d:
            raise ArithmeticError('Incomplete switch input')
        result=np.empty((len(self.primes),self.outputs*2*A.n),dtype=np.uint64)
        for t,p in enumerate(self.primes):
            if ev.batch_lib.switch_finish(A.m,p,A.schur.kernels[t].omega,self.state[t],self.outputs,result[t]):
                raise ArithmeticError('Inverse transform failed')
        z=reconstruct(result,self.primes,self.bound,self.work).reshape(2*self.outputs,A.n)
        z=A.normalize(A.from_schur(z),self.work)
        special=ev.ks_special_prime
        if special!=1:
            z=A.normalize((2*z+special)//(2*special),self.M)
        ev.counts['keyswitch_rows']+=self.outputs*ev.B.d*self.digits
        return z.reshape(self.outputs,2,A.n)
