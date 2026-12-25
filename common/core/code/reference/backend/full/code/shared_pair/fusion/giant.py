"""Chebyshev BSGS with an asymmetric recursive leading block and lazy product sums."""
from kernels import build_cpp,header,integer,arr,residues,reconstruct,ensure_primes,runner
import numpy as np
from depth_eval import coefficients,nearest,trim,factor_chebyshev


def compile_dot():
    lib=build_cpp('dot.cpp')
    lib.tensor_dot.argtypes=header+[arr,integer,integer,arr]
    lib.tensor_dot.restype=integer
    return lib


def raw_dot(ev,terms):
    A=ev.A
    M=min(min(x.modulus,y.modulus) for x,y in terms)
    square=all(x is y for x,y in terms)
    data=[]
    bound=0
    for x,y in terms:
        left=A.normalize([x.c0,x.c1],M)
        right=left if square else A.normalize([y.c0,y.c1],M)
        data.extend(left)
        if not square:
            data.extend(right)
        # 6 terms of delta, <=6 permutations per left coefficient, 3 folds.
        l1=[sum(abs(int(a)) for a in row) for row in left]
        inf=[max(abs(int(a)) for a in row) for row in right]
        bound+=36*64*max(l1[0]*inf[0],l1[1]*inf[1],l1[0]*inf[1]+l1[1]*inf[0])
    if not bound:
        return np.zeros((3,A.n),dtype=object),M
    primes=ensure_primes(A,bound)
    raw=residues(data,primes)
    out=np.empty((len(primes),3*A.n),dtype=np.uint64)
    for j,p in enumerate(primes):
        if ev.dot_lib.tensor_dot(A.m,p,A.schur.kernels[j].omega,raw[j],len(terms),int(square),out[j]):
            raise ArithmeticError('Ciphertext dot product failed')
    schur=reconstruct(out,primes,bound,M).reshape(3,A.n)
    return A.normalize(A.from_schur(schur),M),M


def product_sum(ev,terms):
    if getattr(ev,'native_eval',False):
        return ev.product_batch(terms)[0]
    (z0,z1,z2),M=raw_dot(ev,terms)
    k0,k1=ev.switch([z2],[ev.sq],M)
    ev.counts['mult']+=len(terms)
    norm=ev.A.normalize
    return ev.rescale(runner.Cipher(norm(z0+k0,M),norm(z1+k1,M),M))


def eval_bsgs(ev,c,doublings,degree,step,shift=False):
    if shift:
        c=ev.add_const(c,-runner.mp.mpf(1)/(4*ev.evalmod_radius))
    cache={1:c}
    def basis(j):
        if j not in cache:
            lo=j//2
            twice=ev.scalar(ev.multiply(basis(lo),basis(j-lo)),2)
            cache[j]=ev.add(twice,ev.scalar(c,-1)) if j%2 else ev.add_const(twice,-1)
        return cache[j]

    def linear(poly):
        q=ev.q
        pairs=[(nearest(q*a),basis(i)) for i,a in enumerate(poly) if i and a]
        if not pairs:
            return runner.Cipher(nearest(q*poly[0])*ev.A.one,np.zeros(ev.A.n,dtype=object),c.modulus)
        M=min(y.modulus for _,y in pairs)
        x=nearest(q*q*poly[0])*ev.A.one
        y=np.zeros(ev.A.n,dtype=object)
        for a,t in pairs:
            x+=a*t.c0
            y+=a*t.c1
        return ev.rescale(runner.Cipher(ev.A.normalize(x,M),ev.A.normalize(y,M),M))

    def solve(poly,depth):
        poly=trim(poly)
        n=len(poly)-1
        if n==0 or (n<step and (n-1).bit_length()+1<=depth):
            return linear(poly)
        if n>=1<<depth:
            raise ArithmeticError('Depth budget exceeded')
        split=1<<(depth-1)
        products=[]
        if n>=split:
            high,poly=factor_chebyshev(poly,split)
            products.append((basis(split),solve(high,depth-1)))
        # Lower terms use a common bank of baby steps. Reject a leaf that
        # would have to use its parent's last level for scalar multiplication.
        width=min(step,1+split//2)
        while len(poly)>width:
            pivot=((len(poly)-1)//width)*width
            block,poly=factor_chebyshev(poly,pivot)
            products.append((basis(pivot),linear(block)))
        low=linear(poly)
        return ev.add(product_sum(ev,products),low) if products else low

    if shift:
        cosine=coefficients(ev.evalmod_radius,doublings,degree,runner.mp.mp.prec)[1]
        y=solve(cosine,degree.bit_length())
        for _ in range(doublings):
            y=ev.add_const(ev.scalar(ev.multiply(y,y),2),-1)
        return y

    sine,cosine=(solve(a,degree.bit_length()) for a in
                 coefficients(ev.evalmod_radius,doublings,degree,runner.mp.mp.prec))
    M=min(sine.modulus,cosine.modulus)
    sine,cosine=ev.reduce(sine,M),ev.reduce(cosine,M)
    for j in range(doublings):
        if j+1<doublings and getattr(ev,'pair_double',False) and getattr(ev,'native_eval',False):
            cross,difference=ev.product_batch([(sine,cosine)],pair=True)
            sine,cosine=ev.scalar(cross,2),difference
            continue
        sn=ev.scalar(ev.multiply(sine,cosine),2)
        if j+1==doublings:
            return sn
        cosine=ev.multiply(ev.add(cosine,sine),ev.add(cosine,ev.scalar(sine,-1)))
        sine=sn
