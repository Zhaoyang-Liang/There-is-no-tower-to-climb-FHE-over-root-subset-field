"""Three m=64 coefficient circuits with a single non-Chebyshev pivot.
Exact public Gaussian elimination only, run in offline preparation.
"""
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
from math import gcd
import mpmath as mp

A=(0,1,2,3,4,7,8,14,16,30,32,64)
PARENTS={2:(1,1),3:(1,2),4:(2,2),7:(3,4),8:(4,4),14:(7,7),16:(8,8),30:(14,16),32:(16,16),64:(32,32)}
NODES=((),(30,),(64,),(64,32))
# Each entry is a modified input index, the added input index and the
# leaf pivots of the four nodes. Internal edges cost three more products.
SETS={
    'p':(14,7,((8,14,32),(14,30,32),(8,14,30),(8,14,16))),
    'q':(16,3,((16,32),(14,16,30,32),(14,16,30),(8,14,16))),
    'r':(16,7,((14,16,32),(16,30,32),(14,16,30),(8,14,16)))
}
def degree(k):return 7-len(k)
def add(y,x,f=1):
    for i,c in x.items():
        z=y.get(i,0)+f*c
        if z:y[i]=z
        elif i in y:del y[i]
    return y
def times(x,y):
    z=defaultdict(Q)
    for a,s in x.items():
        for b,t in y.items():
            u=s*t*Q(-1 if a&b&1 else 1,2)
            z[a+b]+=u;z[abs(a-b)]+=u
    return {i:v for i,v in z.items() if v}

def forms(key,num,den):
    t,r,piv=SETS[key]
    basis={0:{0:1},1:{1:1}}
    for j,(a,b) in PARENTS.items():
        v,w=dict(basis[a]),dict(basis[b])
        if j==30:add(v if t==a else w,basis[r],Q(num,den))
        p=add({},times(v,w),-2 if a&b&1 else 2)
        add(p,basis[b-a],-1)
        if j!=30:assert p=={j:1}
        basis[j]=p
    matrix={}
    for k,row in zip(NODES,piv):
        path=1
        x={0:1}
        for a in k:x=times(x,basis[a])
        for j in (0,)+tuple(row):
            y=times(x,basis[j])
            for i in A:
                if i>1<<(degree(k)-1-int(bool(j))):break
                matrix[k,j,i]=times(y,basis[i])
    return matrix,basis[30]

def exact(matrix,order=None):
    # Track elimination on both the output vectors and unit columns.
    # Highest degree first so coefficients beyond 119 cancel exactly.
    pivot={}
    if order is None:order=matrix
    for col in order:
        z=matrix[col].copy();y={col:Q(1)}
        while z:
            j=max(z);a=z[j]
            if j not in pivot:
                pivot[j]=(add({},z,1/Q(a)),add({},y,1/Q(a)))
                break
            v,h=pivot[j]
            add(z,v,-a);add(y,h,-a)
    if not set(range(120))<=pivot.keys():return None
    coords=[]
    for j in range(120):
        z={j:Q(1)};y={}
        while z:
            k=max(z);a=z[k]
            v,h=pivot[k];add(z,v,-a);add(y,h,a)
        check={}
        for c,a in y.items():add(check,matrix[c],a)
        assert check=={j:1}
        coords.append(y)
    return coords

def contraction(row,poly):
    u=defaultdict(mp.mpf)
    for y,a in zip(row,poly):
        for k,q in y.items():u[k]+=a*q.numerator/q.denominator
    return u

@lru_cache(None)
def layout(key,num,den,order='normal'):
    assert den in (1,2) and num in (-2,-1,1,2)
    matrix,tilt=forms(key,num,den)
    if order=='normal':x=list(matrix)
    elif order=='low':x=sorted(matrix,key=lambda j:(j[2],len(j[0]),j[1]))
    elif order=='early':x=sorted(matrix,key=lambda j:(-len(j[0]),j[2],j[1]))
    elif order=='cheap':x=sorted(matrix,key=lambda j:(bool(j[1]),j[2],len(j[0])))
    else:raise ValueError(order)
    row=exact(matrix,x)
    if row is None:raise ValueError('rank below 120')
    return matrix,tilt,row

def compile_tree(key,num,den,poly,order='normal'):
    assert len(poly)==120 and mp.mp.dps>=75
    matrix,tilt,row=layout(key,num,den,order)
    u=contraction(row,poly)
    v=defaultdict(mp.mpf)
    for k,a in u.items():
        for i,q in matrix[k].items():v[i]+=a*q.numerator/q.denominator
    defect=max(abs(v[j]-(poly[j] if j<120 else 0)) for j in range(121))
    assert defect<mp.mpf('1e-61')
    def leaf(k,j):
        y=[u.get((k,j,i),mp.mpf(0)) for i in range(1+(1<<(degree(k)-1-int(bool(j)))))]
        while len(y)>1 and not y[-1]:y.pop()
        assert len(y)>1
        return tuple(y)
    def node(k):
        children=[(s[-1],node(s)) for s in NODES if s and s[:-1]==k]
        children.extend((j,(leaf(k,j),())) for j in SETS[key][2][NODES.index(k)])
        return leaf(k,0),tuple(children)
    tree=node(())
    meta=dict(version=key,numerator=num,denominator=den,order=order,
      columns=len(matrix),exact_identities=len(row),defect=float(defect),tilt={j:str(q) for j,q in tilt.items()},
      magnitudes=[float(max(map(abs,u.values()))),float(sum(abs(z) for z in u.values()))],
      nonzero=sum(bool(a) for a in u.values()),powers=len(PARENTS),terms=3+sum(map(len,SETS[key][2])))
    return tree,meta
