"""Consecutive-point interpolation for polynomials over the same integer order.

Uses 5*(2L-1) coefficient-ring products for degrees (2,L-1), rather than
padding L to a power of two and applying recursive Karatsuba. Small scalar
factorials must be invertible when computing modulo q.
"""
import math,os
import numpy as np

def evaluate(coeff,point,normalize,q):
    out=np.zeros_like(coeff[0],dtype=object)
    # Exact Python integers allow delaying reduction. At m<=64 the extra
    # coefficient size is only O(L log L), avoiding a remainder at every step.
    for c in reversed(coeff):out=out*point+c
    return normalize(out,q)

def interpolate(values,first,normalize,q):
    if q is not None and os.environ.get('TOOM_NATIVE_LIB'):
        from native_toom import transform
        return transform(values,q,first=first)
    differences=np.asarray(values,dtype=object).copy();n=len(differences)
    newton=[];factorial=1
    for j in range(n):
        if j:factorial*=j
        if q is None:
            if np.any(differences[0]%factorial):raise ArithmeticError('Nonintegral divided difference')
            newton.append(differences[0]//factorial)
        else:newton.append(normalize(differences[0]*pow(factorial,-1,q),q))
        differences=differences[1:]-differences[:-1]
    out=np.asarray([newton[-1]],dtype=object)
    for j in range(n-2,-1,-1):
        nxt=np.zeros((len(out)+1,)+out.shape[1:],dtype=object)
        nxt[1:]+=out;nxt[:-1]-=(first+j)*out;nxt[0]+=newton[j]
        out=nxt
    return normalize(out,q)

def multiply(B,x,y,q=None):
    L=B.vdeg;count=2*L-1;first=-(L-1)
    if q is not None and math.gcd(q,math.factorial(max(4,count-1)))!=1:
        raise ValueError('Toom interpolation requires invertible small factorials')
    x=np.asarray(x,dtype=object).reshape(3,L,B.n)
    y=np.asarray(y,dtype=object).reshape(3,L,B.n)
    mixed=hasattr(B.A,'multiply_mixed') and hasattr(B.A,'basis')
    if mixed:
        # Basis conversion is linear: perform it once per input coefficient,
        # instead of once at every Toom point. Output remains in Schur basis.
        y=B.norm(np.asarray([B.A.basis.to_monomial(c) for c in y.reshape(-1,B.n)],dtype=object),q).reshape(3,L,B.n)
    values=[]
    for u in range(-2,3):
        a=evaluate(x,u,B.norm,q);b=evaluate(y,u,B.norm,q)
        products=[]
        points=list(range(first,first+count));native=q is not None and bool(os.environ.get('TOOM_NATIVE_LIB'))
        if native:
            from native_toom import transform
            aa=transform(a,q,points=points);bb=transform(b,q,points=points)
        for j,v in enumerate(points):
            av,bv=(aa[j],bb[j]) if native else (evaluate(a,v,B.norm,q),evaluate(b,v,B.norm,q))
            products.append(B.A.multiply_mixed(av,bv,q) if mixed else B.A.multiply(av,bv,q))
        if native:del aa,bb
        values.append(interpolate(products,first,B.norm,q))
    raw=interpolate(values,-2,B.norm,q)
    return B.reduce(raw,q)
