"""Compile a public EvalMod schedule whose intermediate moduli are
products of NTT-friendly primes. Never change the key or external moduli.
The product table was generated using Lattigo v6.2.0. For a fixed plan
all choices precede evaluation and are independent of the ciphertext.
"""
import math
from collections import Counter
import mpmath as mp
from phase_table import NTT

def nearest(x):
    return int(mp.floor(x+mp.mpf('0.5')))

def compile_plan(cfg,spec):
    assert spec.mode=='complex' and spec.bank>=0
    q=int(cfg['q']);D=int(cfg['linear_weight_scales']['forward'][2])
    end=q**3*D**2;ex=spec.exponents
    shifts=[2*x-y for x,y in zip(ex,ex[1:])]
    # Follow nominal power-of-two levels from the low end. Distribute
    # the final product over as few limbs as possible, each <=60 bits.
    bits=246+shifts[-1];n=(bits+59)//60
    counts=Counter();primes=[];roots=[]
    m=int(cfg['m']);assert m in (8,16,32,64)
    def put(bits):
        assert bits in NTT and counts[bits]<len(NTT[bits])
        p,w=NTT[bits][counts[bits]];counts[bits]+=1
        omega=pow(w,64//m,p)
        assert p not in primes and p.bit_length()==bits and pow(omega,m,p)==p-1
        primes.append(p);roots.append(omega)
    for j in range(n):put(bits//n+int(j<bits%n))
    for v in reversed(shifts[:-1]):put(v)
    h=len(shifts)
    M=[math.prod(primes[:len(primes)-i]) for i in range(h)]+[end]
    orig0=end<<(606-int(cfg['flat']['transfer']))
    assert M[0]<=orig0 and M[0]*10000>=9999*orig0
    chain=[int(cfg['Q']),q,int(cfg['special'])]
    assert all(math.gcd(c,M[0])==1 for c in chain)
    S=[None]*h+[q<<(ex[-1]-46)]
    with mp.workdps(390):
        for j in reversed(range(h)):
            S[j]=mp.sqrt(mp.mpf(S[j+1])*M[j]/M[j+1])
            assert abs(S[j]/(1<<ex[j])-1)<mp.mpf('0.0001')
            if spec.name in ('rise119','wide119') and j==h-1:
                div=1<<(-shifts[-1])
                assert m==64 and M[j]<M[j+1] and (div-1)*M[j]<M[j+1]<(div+1)*M[j]
            else:assert M[j]>M[j+1]
            assert j==h-1 or M[j]%M[j+1]==0
        scales=[mp.nstr(x,380) for x in S[:-1]]+[str(S[-1])]
    return dict(recipe=spec.name,nominal=list(ex),primes=primes,roots=roots,
                moduli=M,scales=scales,version=1)

def levels(cfg,spec):
    plan=cfg['phase_rns']
    assert plan==compile_plan(cfg,spec),'inconsistent native RNS plan'
    M=plan['moduli'];S=[mp.mpf(x) for x in plan['scales'][:-1]]+[int(plan['scales'][-1])]
    q=int(cfg['q']);D=int(cfg['linear_weight_scales']['forward'][2])
    # Retain the old relinearization material and the old divisor rule.
    cs=sorted({q**a*D**b for a in range(16) for b in range(4)})
    K=[min(c for c in cs if c>=m) for m in M[:-1]]
    if spec.name in ('rise119','wide119'):
        K[-1]=q**2*D**3  # unchanged terminal square key, including its n/K
    for i,k in enumerate(K):
        assert int(cfg['Q'])%k==0 and M[i]<=k
        assert abs(S[i]**2*M[i+1]/(S[i+1]*M[i])-1)<mp.mpf('1e-60')
    return M,S,K

def moves(plan):
    # S_j M_i/(S_i M_j) = product of scales S_i ... S_{j-1}.
    # For all i<j the integer multiplier maps a wrap in M_i to an exact
    # multiple of M_j after the one nearest-integer rounding.
    M=plan['moduli']
    with mp.workdps(390):
        S=[mp.mpf(x) for x in plan['scales']]
        v={(i,j):nearest(S[j]*M[i]/(S[i]*M[j]))
           for j in range(1,len(M)) for i in range(j)}
        assert all(1<<30 < c < 1<<1000 for c in v.values())
        return v

