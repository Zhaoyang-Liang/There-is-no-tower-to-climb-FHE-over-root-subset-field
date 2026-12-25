"""Chebyshev decomposition for joint degree / double-angle parameter search.

Uses T_(n+j)=2*T_n*T_j-T_(n-j), recursively split at powers of two.
Small leaves are converted exactly to monomials and evaluated with shared powers.
References: Bossuat et al., ePrint 2020/1203; Lattigo v6 generic polynomial
decomposition and power-basis APIs. This is an independent implementation for
the experimental ciphertext type, not a port of Lattigo's scale scheduler.
"""
import mpmath as mp
import numpy as np
from balanced_evaluator import BalancedEvaluator
from diagnostic_bootstrap import Cipher


def trim(c):
    c=list(c)
    while len(c)>1 and c[-1]==0:c.pop()
    return c


def factor_chebyshev(c,n):
    c=trim(c);q=[mp.mpf(0)]*(len(c)-n);r=list(c[:n])
    q[0]=c[n]
    for k in range(n+1,len(c)):
        q[k-n]=2*c[k];r[2*n-k]-=c[k]
    return trim(q),trim(r)


def leaf_to_monomial(c):
    basis=[[1],[0,1]];out=[mp.mpf(0)]*len(c)
    for j in range(2,len(c)):
        p=[0]*(j+1)
        for k,v in enumerate(basis[-1]):p[k+1]+=2*v
        for k,v in enumerate(basis[-2]):p[k]-=v
        basis.append(p)
    for j,a in enumerate(c):
        for k,v in enumerate(basis[j]):out[k]+=a*v
    return trim(out)


def cosine_chebyshev(omega,degree):
    c=[mp.mpf(0)]*(degree+1);c[0]=mp.besselj(0,omega)
    for j in range(2,degree+1,2):c[j]=2*(-1)**(j//2)*mp.besselj(j,omega)
    return trim(c)

def sine_chebyshev(omega,degree):
    c=[mp.mpf(0)]*(degree+1)
    for j in range(1,degree+1,2):c[j]=2*(-1)**((j-1)//2)*mp.besselj(j,omega)
    return trim(c)


class ChebyshevEvaluator(BalancedEvaluator):
    def chebyshev(self,c,coeff,leaf_size=8,shared_basis=None):
        zero=lambda:Cipher(np.zeros(self.A.n,dtype=object),np.zeros(self.A.n,dtype=object),c.modulus)
        if shared_basis is None:shared_basis=({1:c},{1:c})
        cheb,monomial=shared_basis
        def power(n,cache,is_cheb):
            if n not in cache:
                z=self.multiply(power(n//2,cache,is_cheb),power(n//2,cache,is_cheb))
                cache[n]=self.add_const(self.scalar(z,2),-1) if is_cheb else z
            return cache[n]
        def leaf(a):
            a=leaf_to_monomial(a)
            if len(a)==1:return self.add_const(zero(),a[0])
            # The first Estrin layer multiplies by publicly known constants.
            # Its exact old ciphertext product is (round(q*a)*c0,
            # round(q*a)*c1), with zero quadratic component. Use integer
            # scaling and the identical rounding, without any ring products.
            blocks=[]
            for j in range(0,len(a),2):
                if j+1<len(a):
                    value=self.mul_const(c,a[j+1]);self.counts['mult']+=1
                    blocks.append(self.add_const(value,a[j]))
                else:blocks.append(self.add_const(zero(),a[j]))
            exponent=2
            while len(blocks)>1:
                p=power(exponent,monomial,False);nxt=[]
                for j in range(0,len(blocks),2):
                    nxt.append(self.add(blocks[j],self.multiply(p,blocks[j+1])) if j+1<len(blocks) else blocks[j])
                blocks=nxt;exponent*=2
            return blocks[0]
        def recurse(a):
            a=trim(a);degree=len(a)-1
            if degree<leaf_size:return leaf(a)
            n=1<<(degree.bit_length()-1)
            q,r=factor_chebyshev(a,n)
            return self.add(self.multiply(recurse(q),power(n,cheb,True)),recurse(r))
        return recurse(coeff)

    def evalmod(self,c,doublings,cos_degree,asin_degree):
        K=mp.mpf(self.evalmod_radius)
        # The forward transform supplies x/K; the shift produces (x-1/4)/K.
        x=self.add_const(c,-1/(4*K))
        omega=2*mp.pi*K/(2**doublings)
        w=self.chebyshev(x,cosine_chebyshev(omega,cos_degree))
        for _ in range(doublings):w=self.add_const(self.scalar(self.multiply(w,w),2),-1)
        if asin_degree==0:return w
        w2=self.multiply(w,w)
        coeff=[mp.binomial(2*j,j)/(4**j*(2*j+1)) for j in range(asin_degree+1)]
        return self.multiply(w,self.polynomial(w2,coeff))


class ChebyshevPairEvaluator(ChebyshevEvaluator):
    """Shared Chebyshev powers, then repeated real-pair complex squaring."""
    def evalmod(self,c,doublings,cos_degree,asin_degree):
        K=mp.mpf(self.evalmod_radius);omega=2*mp.pi*K/(2**doublings)
        cache=({1:c},{1:c})
        sine=self.chebyshev(c,sine_chebyshev(omega,cos_degree),shared_basis=cache)
        cosine=self.chebyshev(c,cosine_chebyshev(omega,cos_degree),shared_basis=cache)
        P=min(sine.modulus,cosine.modulus);sine=self.reduce(sine,P);cosine=self.reduce(cosine,P)
        for iteration in range(doublings):
            sn=self.scalar(self.multiply(sine,cosine),2)
            if getattr(self,'pair_product',False):
                if iteration+1==doublings:
                    sine=sn;break  # Only sine is consumed by the output map.
                cn=self.multiply(self.add(cosine,sine),self.add(cosine,self.scalar(sine,-1)))
            else:cn=self.add(self.multiply(cosine,cosine),self.scalar(self.multiply(sine,sine),-1))
            sine,cosine=sn,cn
        if asin_degree==0:return sine
        s2=self.multiply(sine,sine)
        coeff=[mp.binomial(2*j,j)/(4**j*(2*j+1)) for j in range(asin_degree+1)]
        return self.multiply(sine,self.polynomial(s2,coeff))
