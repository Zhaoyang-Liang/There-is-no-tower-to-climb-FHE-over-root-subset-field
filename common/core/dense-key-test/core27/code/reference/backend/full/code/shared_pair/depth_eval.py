"""Depth-constrained Chebyshev decomposition with shared baby steps."""
from functools import lru_cache
import numpy as np
import mpmath as mp
from chebyshev_evaluator import factor_chebyshev, trim, sine_chebyshev, cosine_chebyshev
from diagnostic_bootstrap import Cipher,nearest


@lru_cache(maxsize=16)
def coefficients(radius, doublings, degree, precision):
    with mp.workprec(precision):
        omega=2*mp.pi*radius/(2**doublings)
        return sine_chebyshev(omega,degree),cosine_chebyshev(omega,degree)


def evaluate(ev,c,doublings,degree,leaf=16):
    if leaf<2 or degree<1 or doublings<1:
        raise ValueError('Invalid polynomial parameters')
    powers={1:c}
    def basis(n):
        if n in powers:
            return powers[n]
        lo=n//2
        hi=n-lo
        twice=ev.scalar(ev.multiply(basis(lo),basis(hi)),2)
        powers[n]=ev.add(twice,ev.scalar(c,-1)) if n%2 else ev.add_const(twice,-1)
        return powers[n]

    def linear(coeff):
        # Integer linear combination at scale q^2. One rounding for the sum.
        q=ev.q
        rows=[(nearest(q*a),basis(j)) for j,a in enumerate(coeff) if j and a]
        if not rows:
            return Cipher(nearest(q*coeff[0])*ev.A.one,np.zeros(ev.A.n,dtype=object),c.modulus)
        M=min(t.modulus for _,t in rows)
        x=nearest(q*q*coeff[0])*ev.A.one
        y=np.zeros(ev.A.n,dtype=object)
        for scale,t in rows:
            x=x+scale*t.c0
            y=y+scale*t.c1
        return ev.rescale(Cipher(ev.A.normalize(x,M),ev.A.normalize(y,M),M))

    def recurse(poly,budget):
        poly=trim(poly)
        n=len(poly)-1
        if n==0 or (n<leaf and (n-1).bit_length()+1<=budget):
            return linear(poly)
        if budget<1 or n>=2**budget:
            raise ArithmeticError('Insufficient depth for polynomial')
        split=1<<(n.bit_length()-1)
        high,low=factor_chebyshev(poly,split)
        # The low branch is added after the multiplication, so retains one level.
        return ev.add(ev.multiply(basis(split),recurse(high,budget-1)),recurse(low,budget))

    sine,cosine=(recurse(poly,degree.bit_length()) for poly in
                 coefficients(ev.evalmod_radius,doublings,degree,mp.mp.prec))
    M=min(sine.modulus,cosine.modulus)
    sine,cosine=ev.reduce(sine,M),ev.reduce(cosine,M)
    for step in range(doublings):
        sn=ev.scalar(ev.multiply(sine,cosine),2)
        if step==doublings-1:
            return sn
        cosine=ev.multiply(ev.add(cosine,sine),ev.add(cosine,ev.scalar(sine,-1)))
        sine=sn
