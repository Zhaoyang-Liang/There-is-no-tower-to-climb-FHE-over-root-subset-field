"""Evaluate independent m=64 mixed-polynomial products by multiplicative depth.
Do not reassociate any sums across multiplication/rescale boundaries.
"""
from collections import defaultdict
from words import Pair
from giant import nearest
from forward129 import check
from tilt_plan import PARENTS, NODES

def evaluate(op,flow,cache,linear):
    by_depth=defaultdict(list)
    def visit(node,path):
        low,children=node
        if not children:return
        by_depth[7-len(path)].append((path,low,children))
        for j,c in children:visit(c,path+(j,))
    visit(op.tree,())
    check(set(p for r in by_depth.values() for p,*_ in r)==set(NODES),'tree shape')
    states={}
    for h in range(1,8):
        l=h-1
        jobs=[];dest=[]
        for j,(a,b) in PARENTS.items():
            if (j-1).bit_length()!=h:continue
            x=flow.mov(cache[a],l)
            y=x if a==b else flow.mov(cache[b],l)
            if j==30:
                check(op.tilt_at==(14,7,1) and a==14,'mixed input')
                z=flow.mov(cache[7],l)
                x=Pair(flow.affine([(1,x.data),(1,z.data)],flow.ps[l]),l)
            post=None if a==b else (op.low_power(cache[abs(a-b)],h) if op.mergelow else flow.mov(cache[abs(a-b)],h))
            const=-nearest(2*op.S[h]) if a==b else 0
            jobs.append(([(x,y)],bool(a&b&1),post,-1,const))
            dest.append((cache,j))
        for path,low,children in by_depth[h]:
            terms=[]
            for j,child in children:
                x=flow.mov(cache[j],l)
                y=states[path+(j,)] if child[1] else linear(child[0],l)
                terms.append((x,y))
            jobs.append((terms,False,linear(low,h,True),1,0))
            dest.append((states,path))
        check(1<=len(jobs)<=3 and all(u.l==l and v.l==l for t,*_ in jobs for u,v in t),'level inputs')
        values=flow.batch(jobs,l)
        check(len(values)==len(dest) and all(v.l==h for v in values),'batch output')
        for (bank,k),v in zip(dest,values):bank[k]=v
    return states[()]
