"""Certified short return tables. Read only the original public key.
The first two layers share q^3 D^2. The final layer is reduced at q^3
before projection to its own product. No change to ciphertext rounding.
"""
import math
from time import perf_counter
import numpy as np
from forward129 import check
from front_project import Projection,divup
from roots74 import PAIRS48
from fused import Composed,library

class ReturnScale(Projection):
    def __init__(self,comp,guard,tables,diag,tail):
        self.op=op=comp.engine.wordops
        m=op.A.m;ev=op.ev;self.g=comp.gadget;self.Q=comp.Q;self.W=comp.work
        self.exactlib=library(False,0)
        check(32<=guard<=60 and m==74 and self.W==ev.ks_special_prime*self.Q,'return conversion')
        self.u,self.omega=PAIRS48[0];u=self.u
        self.lift=False
        self.wire=getattr(comp.engine.opt,'wire_dot',False)
        def per(t,z):
            a=4*m*3*3*(m-3)*int(abs(t).max())+int(abs(z).max())
            return 1+divup(a,u)
        bc=[per(a,z) for a,z in zip(tables,diag)]
        # Each of two complex input blocks has two real inputs, d digits.
        # Use the largest possible digit, separately for the last layer.
        levels=[5] if tail else [3,4]
        direct=max(3*m*6*max(int(row.sum()) for row in comp.engine.coeff.sizes[i]) for i in levels)
        w=comp.gadget//2
        inner=2*comp.depth*w*sum(bc)
        self.b=op.convert.row_sum*(3*16*m**3*6*inner+direct)
        self.drop=1 if tail else comp.D
        n=self.Q//self.drop
        T=1;self.ps=[];self.roots=[]
        for p,r in PAIRS48[1:]:
            if T>=n*self.b<<guard:break
            check(1<<47<p<1<<48 and pow(r,150,p)==p-1,'return root')
            self.ps.append(p);self.roots.append(r);T*=p
        check(T>=n*self.b<<guard and len(self.ps)<=40,'return guard margin')
        self.T=T;self.S=T*u
        self.meta=dict(primes=len(self.ps),product_bits=T.bit_length(),block_errors=bc,extra_prime=u,
            guard_actual=math.log2(T/(n*self.b)),guard=guard,direct=direct,digit_bound=w,
            projection_modulus=self.Q,error_bound=self.b,drop=self.drop,basis_row_sum=op.convert.row_sum)
    def finish(self,values,M,drop):
        check(drop==self.drop,'unexpected return divisor')
        return super().finish(values,M,drop)

