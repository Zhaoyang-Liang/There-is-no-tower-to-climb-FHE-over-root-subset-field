"""Proof-of-concept, first forward axis only. Fall back unless a single digit is certified."""
from common import REF,runner,libraries,load_layer,check_equal,Fused,HERE
from engine import AxisEvaluator
from kernels import ensure_primes,residues,build_cpp,arr,integer,header,reconstruct
from pathlib import Path
from time import monotonic
import json
import numpy as np


def compile_transpose():
    lib=build_cpp(HERE/'transpose.cpp')
    lib.expand_first.argtypes=header+[arr,arr,arr,arr,integer,arr]
    lib.expand_first.restype=integer
    return lib


def l1(x):
    return sum(abs(int(z)) for z in x.flat)


def inf(x):
    return max(abs(int(z)) for z in x.flat)


class Transposed(AxisEvaluator):
    def __init__(self,*args,transpose_lib,**opts):
        super().__init__(*args,**opts)
        self.tr=transpose_lib

    def layer(self,inputs,direction,stage,preloaded=None):
        if direction!='forward' or stage!=0 or set(inputs)!={0} or self.A.m!=8:
            return super().layer(inputs,direction,stage,preloaded)
        t=monotonic()
        labels=sorted(e['output'] for e in self.cfg['stages']['forward'][0])
        if len(set(labels))!=len(labels) or any(e['input']!=0 for e in self.cfg['stages']['forward'][0]):
            return super().layer(inputs,direction,stage,preloaded)
        weights=load_layer(self.root,self.cfg,direction,0) if preloaded is None else preloaded
        cap=0
        P=self.ks_special_prime
        c=inputs[0]
        M=c.modulus
        A=self.A
        N=A.n
        O=len(labels)
        d=self.B.d
        growth=6*3*2*3**4*(11*A.m-1)
        sc=int(A.coefficient_bound//(36*A.schur.coefficient_bound))
        W=np.zeros((O,d+1,N),dtype=object)
        for j,o in enumerate(labels):
            v,w=weights[o,0]
            if v.shape!=(N,) or w.shape!=(d,N):raise ValueError('Bad dimension')
            W[j,:d]=w
            W[j,-1]=P*v
            cap=max(cap,growth*sc*l1(self.schur(w))*inf(c.c1))
        if 2*cap>=min(M,self.base):
            return super().layer(inputs,direction,stage,weights)
        # Assemble two B elements from the existing key, without a new key.
        key=A.normalize([key[0] for key in self.ek],P*M)
        coeff=np.zeros((3,d,N),dtype=object)
        for h in (0,1):coeff[h]=self.schur(key[:,h])
        coeff[2,0]=P*A.one
        ci=np.asarray([c.c0,c.c1],dtype=object)
        direct=self.schur(ci)
        plain=np.zeros((2,2,N),dtype=object)
        plain[0,1]=c.c1
        plain[1,1]=c.c0
        # Schur coefficient bounds for the two lanes, before applying output weights.
        gmax=growth*(max(l1(coeff[0]),l1(coeff[1]))*inf(c.c1)+P*inf(c.c0))
        bound=max(1,384*max(N*gmax*sum(inf(r) for r in v[:-1])+
                            max(l1(q) for q in direct)*inf(v[-1]) for v in W))
        primes=ensure_primes(A,bound)
        buffers=[residues(v,primes) for v in (coeff,plain,direct,W)]
        out=np.empty((len(primes),2*O*N),dtype=np.uint64)
        mid=monotonic()
        def run(j):
            rc=self.tr.expand_first(A.m,primes[j],A.schur.kernels[j].omega,
                                     *(v[j] for v in buffers),O,out[j])
            if rc:raise ArithmeticError(rc)
        self.parallel(run,len(primes))
        end=monotonic()
        result=reconstruct(out,primes,bound,M*P).reshape(2*O,N)
        z=A.normalize(A.from_schur(result),M*P)
        z=A.normalize((2*z+P)//(2*P),M).reshape(O,2,N)
        scale=runner.weight_scale(self.cfg,direction,stage)
        answer={o:self.rescale(runner.Cipher(x,y,M),scale) for o,(x,y) in zip(labels,z)}
        self.counts['trace_layers']+=O
        self.counts['keyswitch_rows']+=d
        self.profile.append(dict(transposed=True,cap_bits=cap.bit_length(),primes=len(primes),
                                 prepare=mid-t,kernel=end-mid,finish=monotonic()-end))
        return answer


