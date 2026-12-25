"""Retain the entire last balanced quotient for a public gadget input.
The projection certificate and the original integer reference both
use the resulting coefficient bounds, also on a fallback.
"""
import math
from types import SimpleNamespace

def rule(k,n,base,p,short,minimum=19):
    d=1
    while base**d<k:d+=1
    h=base//2
    def info(t):
        u=base**(t-1)
        cap=(k//2+u//2)//u
        return cap,(t-1)*h+cap
    rows=d
    if short and d>=2:
        cap,s=info(d-1)
        if 6*cap<1<<191 and (s*n<<minimum)<=p*k:
            rows=d-1
    cap,s=info(rows)
    # Exactly the same conservative bound as in the original full-width
    # plan unless the top row is explicitly changed.
    bound=d*h if rows==d else s
    return SimpleNamespace(d=rows,prior=d,bound=bound,wide=rows<d,
        top_bits=cap.bit_length(),margin=round(math.log2(p*k/(n*s)),4))

def configure(op):
    short=getattr(op.engine.opt,'tail_digits',False)
    q=op.ev.base
    if short:
        assert op.A.m==64 and q==3**80 and op.ev.ks_special_prime==2**144+175
        assert op.join_mode in ('reference','spectral') and len(set(op.L))==len(op.L)
        assert op.spec.name in ('tree119','rise119','wide119')
    return {k:rule(k,n,q,op.ev.ks_special_prime,short) for k,n in zip(op.L,op.M[1:])}
