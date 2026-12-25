"""Optional fixed-key Estrin evaluation; base evaluator remains the reference.

Public constants are encoded at scale q. Every product is rescaled once;
branch alignment uses only modulus projection, with no additional rounding.
This implementation retains a layer of blocks (O(D) ciphertexts), not the
depth-first O(log D) workspace claimed by more carefully scheduled variants.
"""
import numpy as np
import mpmath as mp
from diagnostic_bootstrap import Evaluator, Cipher


def polynomial_depth(coefficient_count):
    if coefficient_count < 1:
        raise ValueError('Require a nonempty coefficient list')
    return (coefficient_count-1).bit_length()


class BalancedEvaluator(Evaluator):
    def polynomial(self, c, coeff):
        if not len(coeff):
            raise ValueError('Require a nonempty coefficient list')
        zero=Cipher(np.zeros(self.A.n,dtype=object),
                    np.zeros(self.A.n,dtype=object),c.modulus)
        blocks=[self.add_const(zero,a) for a in coeff]
        power=c
        while len(blocks)>1:
            next_blocks=[]
            for j in range(0,len(blocks),2):
                if j+1<len(blocks):
                    next_blocks.append(self.add(blocks[j],self.multiply(power,blocks[j+1])))
                else:
                    # A short final block carries forward without a rescale.
                    next_blocks.append(blocks[j])
            blocks=next_blocks
            if len(blocks)>1:
                power=self.multiply(power,power)
        return blocks[0]


class FusedBalancedEvaluator(BalancedEvaluator):
    """Forward weights include alpha; backward weights include 1/(2*pi)."""
    def evalmod(self,c,doublings,cos_degree,asin_degree):
        alpha=2*mp.pi/(2**doublings)
        v=self.add_const(c,-alpha/4)
        v2=self.multiply(v,v)
        w=self.polynomial(v2,[mp.mpf((-1)**j)/mp.factorial(2*j) for j in range(cos_degree+1)])
        for _ in range(doublings):w=self.add_const(self.scalar(self.multiply(w,w),2),-1)
        w2=self.multiply(w,w)
        poly=self.polynomial(w2,[mp.binomial(2*j,j)/(4**j*(2*j+1)) for j in range(asin_degree+1)])
        return self.multiply(w,poly)


class FusedPairEvaluator(BalancedEvaluator):
    """Square a sine/cosine pair; local Euclidean Jacobian norm is 2 on the unit circle.

Input is alpha*x with alpha fused into forward weights. Output is arcsin(sin(2*pi*x));
backward weights contain 1/(2*pi). This avoids the scalar cosine map's derivative 4*c.
"""
    def evalmod(self,c,doublings,cos_degree,asin_degree):
        # Degree-seven fits need one fewer balanced layer than degree-twelve Taylor;
        # the extra multiplication by c to form sine uses that saved layer.
        cos_coeff=list(reversed(mp.chebyfit(lambda t:mp.cos(mp.sqrt(t)),[0,1],cos_degree+1)))
        sin_coeff=list(reversed(mp.chebyfit(lambda t:mp.sin(mp.sqrt(t))/mp.sqrt(t) if t else mp.mpf(1),[0,1],cos_degree+1)))
        c2=self.multiply(c,c)
        cosine=self.polynomial(c2,cos_coeff)
        sine=self.multiply(c,self.polynomial(c2,sin_coeff))
        cosine=self.reduce(cosine,sine.modulus)
        for _ in range(doublings):
            next_sine=self.scalar(self.multiply(sine,cosine),2)
            next_cosine=self.add(self.multiply(cosine,cosine),self.scalar(self.multiply(sine,sine),-1))
            sine,cosine=next_sine,next_cosine
        s2=self.multiply(sine,sine)
        coeff=[mp.binomial(2*j,j)/(4**j*(2*j+1)) for j in range(asin_degree+1)]
        return self.multiply(sine,self.polynomial(s2,coeff))
