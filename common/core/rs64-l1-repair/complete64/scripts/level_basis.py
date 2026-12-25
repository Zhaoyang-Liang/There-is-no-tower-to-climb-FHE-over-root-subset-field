"""Precompute a polynomial tree with level restriction instead of rescaling
on every basis edge. All coefficients are public and computed before timing.
The polynomials are expressed in H_j = i^(j mod 2) T_j. The actual non-
dyadic levels are used for every leading coefficient and lower term.
"""
from dataclasses import dataclass
import mpmath as mp
import phase_tree as pt

def mon(j,a=1):
    return [mp.mpf(0)]*j+[mp.mpf(a)]

def accumulate(v,u,a=1):
    assert len(v)>=len(u)
    for j,b in enumerate(u):v[j]+=a*b
    return v

def product(x,y):
    z=[mp.mpf(0)]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        if not a:continue
        for j,b in enumerate(y):
            if not b:continue
            c=a*b*(-1 if i&j&1 else 1)/2
            z[i+j]+=c
            z[abs(i-j)]+=c
    return z

def split(x,y):
    # Divide in the H basis. Degrees are small and leading coefficients
    # are bounded away from zero. In particular H_0 H_i = H_i.
    n=len(x)-1;j=len(y)-1
    assert j>=1 and n>=j and y[j]
    q=[mp.mpf(0)]*(n-j+1);v=list(x)
    for k in range(n-j,-1,-1):
        a=v[k+j]/y[j]
        if k:a*=(-2 if k&j&1 else 2)
        q[k]=a
        accumulate(v,product(mon(k),y),-a)
    assert max(map(abs,v[j:]))<mp.mpf('1e-65')
    return q,v[:j]

@dataclass
class Rule:
    a:int
    b:int
    factor:int
    post:int
    constant:int
    gain:int

class Basis:
    def __init__(self,spec,M,S,plan,poly,extra=None):
        assert mp.mp.dps>=80
        self.S=S
        self.rules={}
        self.p={0:mon(0),1:mon(1)}
        self.g={0:0,1:0}
        self.ex=spec.exponents
        self.width=spec.width
        self.extra=extra or {}
        self.M=M
        self.plan=plan
        self.tree=self.compile(plan,poly,plan.depth)
        result=self.recover(self.tree,plan.depth)
        assert len(result)==len(poly)
        self.defect=max(abs(a-b) for a,b in zip(result,poly))
        assert self.defect<mp.mpf('1e-60')
        self.max_basis_error=max(sum(abs(t) for t in accumulate(
              [z/(1<<self.g[j]) for z in y],mon(j),-1)) for j,y in self.p.items())
        assert self.max_basis_error<mp.mpf('0.00001')
    def basis(self,j):
        if j in self.p:return self.p[j]
        e=self.ex;S=self.S;M=self.M
        a,b=pt.parents(j,self.width)
        if j<=self.width and j%2==0:a=b=j//2
        d=abs(a-b);x=self.basis(a);y=self.basis(b);z=self.basis(d)
        ia,ib,id,l=map(pt.level,[a,b,d,j]);h=l-1
        assert h==max(ia,ib) and (not d or id<=l)
        # Ensure both coefficients are integers at the nominal dyadic scales.
        u=1+2*e[h]-e[ia]-e[ib]-self.g[a]-self.g[b]
        v=e[l]-e[id]-self.g[d] if d else 0
        g=max(0,-u,-v,self.extra.get(j,0));self.g[j]=g
        f=(-1 if a&b&1 else 1)*(1<<(g+u))
        post=-(1<<(g+v)) if d else 0
        c=0 if d else -int(mp.floor((1<<g)*S[l]+mp.mpf('.5')))
        assert abs(f)<=1<<24 and abs(post)<=1<<24 and g<=20
        self.rules[j]=Rule(a,b,f,post,c,g)
        # The exact pre-rounding multiplier is n/m, including at a level
        # where the scale is not precisely a power of two.
        r=mp.mpf(f)*S[ia]*S[ib]*M[l]/(S[l]*M[h])
        w=[r*t for t in product(x,y)]
        if d:accumulate(w,z,mp.mpf(post)*S[id]/S[l])
        else:w[0]+=mp.mpf(c)/S[l]
        assert w[-1]>0
        self.p[j]=w
        return w
    def compile(self,plan,poly,target):
        assert len(poly)==plan.degree+1
        v=list(poly);child=[]
        for j,t in plan.terms:
            y=self.basis(j)
            assert pt.level(j)<target
            q,v=split(v,y)
            mult=self.S[target-1]/self.S[pt.level(j)]
            child.append((j,self.compile(t,[a*mult for a in q],target-1)))
        assert len(v)==plan.low+1
        coeff=[mp.mpf(0)]*len(v)
        for i in range(plan.low,-1,-1):
            y=self.basis(i)
            a=v[i]/y[i]
            coeff[i]=a
            accumulate(v,y,-a)
        assert max(map(abs,v))<mp.mpf('1e-64')
        return tuple(coeff),tuple(child)
    def recover(self,tree,target):
        low,child=tree
        z=[mp.mpf(0)]*len(low)
        for j,a in enumerate(low):accumulate(z,self.p[j],a)
        for j,h in reversed(child):
            u=product(self.p[j],self.recover(h,target-1))
            l=target-1
            a=self.S[pt.level(j)]*self.S[l]*self.M[target]/(self.S[target]*self.M[l])
            z.extend([mp.mpf(0)]*(len(u)-len(z)))
            accumulate(z,u,a)
        return z
    def meta(self):
        return dict(power_rules={j:vars(r) for j,r in sorted(self.rules.items())},
            coefficient_defect=float(self.defect),max_basis_error=float(self.max_basis_error))

def assign(tree,target,basis,linear,product,cut):
    low,children=tree
    if not children:return linear(low,target)
    terms=[(cut(basis(j),target-1),assign(c,target-1,basis,linear,product,cut)) for j,c in children]
    assert all(a.l==b.l==target-1 for a,b in terms)
    return product(terms,post=linear(low,target))
