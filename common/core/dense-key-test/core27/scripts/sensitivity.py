"""Screen publicly specified approximation circuits on a synthetic real grid.
This computes exact chain-rule derivatives of the ideal arithmetic DAG, with
unit test perturbations after products, rounded linear maps and level moves.
The Euclidean score is a ranking proxy, never a distributional guarantee.
"""
import json,itertools,math,sys
from collections import Counter
import numpy as np
import runtime
runtime.build()
from giant import coefficients,trim,factor_chebyshev
import mpmath as mp

original=(50,55,53,52,51,50,49,46,46,45,44,43,42,70)

class Node:
    def __init__(self,value,level,parents,source):
        self.value=value;self.level=level;self.parents=parents
        self.source=source;self.grad=0.

def gradients(mode='paired',width=8,doubles=6,degree=127,wrapping=0,domain='full',bank=-1):
    radius=802
    # Cover the full contract, both endpoints, and the high-precision vicinity
    # around the integers. The second grid changes aggregation only.
    grid=np.arange(-800,801)
    if domain=='central':grid=np.arange(-160,161)
    X=(grid[:,None]+np.array([-.125,-1.e-4,0.,1.e-4,.125])[None,:]).reshape(-1)/radius
    phi=(wrapping-.25)/radius if mode=='cosine' else 0
    depth=degree.bit_length()
    exponent=depth+doubles
    nodes=[];counts=Counter()
    def add(value,l,parents=(),source=''):
        node=Node(value,l,parents,source);nodes.append(node);return node
    start=add(1j*X if mode=='complex' else X+phi,0,[],'input')
    def move(x,l):
        assert x.level<=l
        if x.level==l:return x
        return add(x.value,l,[(x,1)],'move')
    def join(x,y,c):
        l=max(x.level,y.level)
        return add(x.value+c*y.value,l,[(move(x,l),1),(move(y,l),c)])
    def product(terms,k=1):
        l=max(x.level for row in terms for x in row)
        parents=[];v=0
        for a,b in terms:
            x=move(a,l);y=x if a is b else move(b,l)
            parents.extend([(x,k*y.value),(y,k*x.value)])
            v+=k*x.value*y.value
        counts['relins']+=1;counts['terms']+=len(terms)
        return add(v,l+1,parents,'product')
    powers={1:start}
    def basis(j):
        if j in powers:return powers[j]
        if bank>=0:
            import phase_tree as pt
            a,b=pt.parents(j,width)
        elif j==2:a=b=1
        elif j%2:a=j//2;b=j-a
        else:a=2*(j//4);b=j-a
        x=product([(basis(a),basis(b))],-2 if mode=='complex' and a%2 and b%2 else 2)
        l=(j-1).bit_length();assert x.level==l
        if a!=b:x=join(x,basis(abs(a-b)),-1)
        else:x=add(x.value-1,l,[(x,1)])
        powers[j]=x
        return x
    def linear(poly):
        items=[(float(a),basis(j)) for j,a in enumerate(poly) if j and a]
        if not items:return add(float(poly[0]),0)
        l=max(x.level for a,x in items)
        parents=[(move(x,l) if x.level==0 and l else x,a) for a,x in items]
        return add(float(poly[0])+sum(x.value*a for x,a in parents),l+1,parents,'linear')
    def solve(poly,d):
        poly=trim(poly);n=len(poly)-1
        if n==0 or (n<width and (n-1).bit_length()+1<=d):return linear(poly)
        pivot=1<<(d-1);terms=[]
        if n>=pivot:
            hi,poly=factor_chebyshev(poly,pivot)
            terms.append((basis(pivot),solve(hi,d-1)))
        w=min(width,max(2,pivot//2))
        while len(poly)>w:
            i=(len(poly)-1)//w*w
            hi,poly=factor_chebyshev(poly,i)
            terms.append((basis(i),linear(hi)))
        low=linear(poly)
        return join(product(terms),low,1) if terms else low
    poly=coefficients(radius,doubles,degree,mp.mp.prec)
    if mode=='cosine':
        c=move(solve(poly[1],depth),depth)
        for i in range(doubles):
            y=product([(c,c)],2);c=add(y.value-1,y.level,[(y,1)])
        out=c
    elif mode=='complex':
        full=[poly[1-j%2][j] for j in range(degree+1)]
        if bank>=0:
            import phase_tree as pt
            tree=pt.compiled(pt.build(degree,width,bank),full)
            c=move(pt.evaluate(tree,basis,linear,product,lambda x,y:join(x,y,1)),depth)
        else:c=move(solve(full,depth),depth)
        for i in range(doubles):c=product([(c,c)])
        out=add((-1j*(c.value-1)).real,c.level,[(c,-1j)])
    elif mode=='paired':
        s,c=[move(solve(p,depth),depth) for p in poly]
        for j in range(doubles):
            y=product([(s,c)],2)
            if j<doubles-1:
                c=add(c.value*c.value-s.value*s.value,y.level,[(c,2*c.value),(s,-2*s.value)],'product')
                counts['relins']+=1
            s=y
        out=s
    else:raise ValueError(mode)
    assert out.level==exponent
    out.grad=1
    for node in reversed(nodes):
        for x,w in node.parents:x.grad=x.grad+w*node.grad
    per=np.zeros((exponent+1,len(X)))
    unit=np.zeros_like(per)
    for node in nodes:
        if node.source:
            per[node.level]+=abs(node.grad)**2
            unit[node.level]+=abs(node.grad)
    error=abs(out.value-np.sin(2*np.pi*radius*X))
    rms=lambda a:np.sqrt(np.mean(a*a,axis=-1))
    return dict(mode=mode,width=width,degree=degree,doubles=doubles,wrapping=wrapping,
       rms_weight=np.sqrt(per.mean(axis=1)),max_weight=unit.max(axis=1),
       clear_max=float(error.max()),clear_rms=float(rms(error)),**counts)

def score(w,ex):
    return -math.log2(float(np.linalg.norm(w/np.exp2(np.asarray(ex,dtype=float)))))
def allocate(w,guard=0,end=70,margin=14,transfer=0):
    # Integer DP. All moves after level 0 allow exact grid alignment at
    # powers of two. Preserve the total modulus ratio and stated shift guard.
    first=50+guard;budget=606-transfer-2*first+end
    assert budget>0
    lower=32;upper=61
    dp={(first,0):(0.,[first])}
    for i,a in enumerate(w[1:-1],1):
        nxt={}
        left=len(w)-2-i
        for (last,b),(cost,path) in dp.items():
            lo=max(lower,budget-b-upper*left)
            hi=min(upper,2*last-margin,budget-b-lower*left)
            for e in range(lo,hi+1):
                k=(e,b+e);prob=cost+float(a*a)*2.**(-2*e)
                if k not in nxt or prob<nxt[k][0]:nxt[k]=prob,path+[e]
        dp=nxt
    z,path=min(v for (last,b),v in dp.items() if b==budget and 2*last-end>=margin)
    plan=path+[end]
    assert sum(2*x-y for x,y in zip(plan,plan[1:]))==606-transfer
    return plan
def demo():
    mp.mp.dps=90
    for mode,width,r,d in [('paired',8,6,127),('paired',16,6,127),('cosine',16,6,127),
                          ('cosine',16,5,223),('cosine',16,5,207),('cosine',16,6,119),
                          ('paired',8,7,63),('cosine',8,7,63),('cosine',8,7,79),('cosine',8,8,47)]:
        g=gradients(mode,width,r,d)
        r0=g.pop('rms_weight');m0=g.pop('max_weight')
        weights=r0.copy()
        plans={}
        for guard in (0,3,6):
            ex=allocate(weights,guard)
            if len(ex)==len(original):g['old']=round(score(weights,original),3)
            plans[guard]=[round(score(weights,ex),3),round(score(m0,ex),3),ex]
        g.update(rms=np.round(np.log2(r0),2).tolist(),plans=plans)
        print(json.dumps(g),flush=True)
if __name__=='__main__':demo()
