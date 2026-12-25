"""Plan a depth-bounded polynomial as sums of products of reusable bases.
All selection and polynomial division are public preprocessing.
"""
from dataclasses import dataclass
from functools import lru_cache
import json,sys

def level(j):
    return (j-1).bit_length() if j else 0

@dataclass(frozen=True)
class Plan:
    degree:int
    depth:int
    low:int
    terms:tuple
    @property
    def leaves(self):return 1+sum(t.leaves for _,t in self.terms)
    @property
    def relin(self):return int(bool(self.terms))+sum(t.relin for _,t in self.terms)
    @property
    def span(self):
        return set(range(1,self.low+1)).union(*(h.span|{j} for j,h in self.terms))
    def tree(self):
        return [self.low]+[[j,h.tree()] for j,h in self.terms]

def pivots(width,bank,mx):
    # Supply a closed set of basis powers with a known addition chain.
    # The optional 3/2 step is always a single product of two powers of two.
    assert 2<=width<=16 and width&(width-1)==0
    available=set(range(1,width+1))
    j=width
    while j<=mx:
        available.add(j)
        if j>width and bank&(1<<(level(j)-level(width)-1)):available.add(j+j//2)
        j*=2
    return sorted(v for v in available if v<=mx)

def parents(j,width):
    if j==2:return 1,1
    if j>width:
        if j&(j-1)==0:return j//2,j//2
        high=1<<(j.bit_length()-1)
        assert j==high+high//2
        return high,high//2
    if j%2:return j//2,j-j//2
    return 2*(j//4),j-2*(j//4)

def closure(plan,width):
    seen=set()
    def gather(j):
        if j<=1 or j in seen:return
        a,b=parents(j,width)
        assert a+b==j and max(level(a),level(b))+1==level(j)
        for t in a,b,abs(a-b):gather(t)
        seen.add(j)
    for j in plan.span:gather(j)
    return sorted(seen)

def build(n,width,bank,ratio=3):
    depth=n.bit_length()
    allowed=pivots(width,bank,1<<(depth-1))
    @lru_cache(None)
    def solve(n,d):
        lim=1<<(d-1) if d>0 else 0
        if n<=min(width,lim):
            return 0,Plan(n,d,n,())
        if d<=0 or n>=(1<<d):return 1<<40,None
        # All products in this step share relinearization. The remainder
        # may be another summand at the same level.
        best=None
        for j in allowed:
            if j>n or j>lim or 2*j<=n:continue
            ca,a=solve(n-j,d-1)
            cb,b=solve(j-1,d)
            if a is None or b is None:continue
            if len(b.terms)>=8:continue
            value=ca+cb+(1+ratio*int(not b.terms))*(20-d)
            key=(value,len(b.terms),-j)
            if best is None or key<best[0]:best=(key,Plan(n,d,b.low,((j,a),)+b.terms))
        if best is None:return 1<<40,None
        return best[0][0],best[1]
    root=solve(n,depth)[1]
    if root is not None:
        assert root.span<=set(allowed)
        def check(t):
            if t.terms:
                assert t.depth>=1+max(max(level(j),child.depth if child.terms else level(child.low)+1) for j,child in t.terms)
            for j,child in t.terms:check(child)
        check(root)
    return root

def certificate(plan,width):
    # Count actual basis elements only. The polynomial identity is checked
    # independently by the coefficient tests in verify_tree.py.
    powers=closure(plan,width)
    return dict(tree=plan.tree(),powers=powers,relins=plan.relin+len(powers),
                products=plan.leaves-1+len(powers),linear=plan.leaves)

def main():
    for n in (119,127,71):
        seen=set()
        for w in (4,8,16):
            for bank in (0,1,2,3):
                t=build(n,w,bank)
                if t is None or t in seen:continue
                seen.add(t)
                info=certificate(t,w)
                print(json.dumps(dict(degree=n,width=w,bank=bank,**info)))

def factor(poly,j):
    # Long division in H_j. H_j = i*T_j for odd j. The quotient
    # changes sign on odd coordinates when the leading basis is also odd.
    assert j<len(poly)<=2*j
    low=list(poly[:j])
    hi=[poly[j]]
    for k in range(j+1,len(poly)):
        hi.append((-2 if k%2==0 and j%2==1 else 2)*poly[k])
        low[2*j-k]-=poly[k]
    return hi,low

def compiled(plan,poly):
    assert len(poly)==plan.degree+1
    terms=[]
    for j,child in plan.terms:
        hi,poly=factor(poly,j)
        terms.append((j,compiled(child,hi)))
    assert len(poly)==plan.low+1
    return tuple(poly),tuple(terms)

def evaluate(tree,basis,linear,product,add,post=False):
    low,children=tree
    terms=[(basis(j),evaluate(c,basis,linear,product,add,post)) for j,c in children]
    y=linear(low)
    if terms and post:return product(terms,post=y)
    return add(product(terms),y) if terms else y

if __name__=='__main__':main()


def assigned(tree,target,basis,linear,product,absorb=False):
    """Evaluate a leaf once, directly at its consumer's residue level."""
    low,children=tree
    if not children:return linear(low,target)
    terms=[(basis(j),assigned(c,target-1,basis,linear,product,absorb)) for j,c in children]
    assert max(b.l for _,b in terms)==target-1 and all(a.l<target for a,b in terms)
    return product(terms,post=linear(low,target,True) if absorb else linear(low,target))


def doubled(tree,levels=0):
    """All precomputed basis elements except degree zero have gain two.
    Pay each gain once in the corresponding leaf, including every earlier
    nonconstant pivot along its path. Compute this only during preparation.
    """
    low,children=tree
    return (tuple(a/(1<<(levels+int(bool(i)))) for i,a in enumerate(low)),
            tuple((j,doubled(c,levels+1)) for j,c in children))
