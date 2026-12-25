"""One real-ring lane per sparse set disjoint from its conjugate; not one lane per complex label."""
from itertools import combinations
from collections import defaultdict,Counter
from functools import lru_cache
from math import comb
import numpy as np
from unittest.mock import patch
def demand(c,why):
    if not c:raise ValueError(why)

def matchings(ids):
    if not ids:
        yield {}
        return
    i=ids[0]
    for j in ids[1:]:
        for t in matchings([a for a in ids if a not in (i,j)]):
            yield {i:j,j:i,**t}

def attempt(m,sigma,width):
    def edge(i):return (i+1)%m
    def bucket(i,k):
        t=tuple(sorted((i,edge(i),k)))
        return min(t,tuple(sorted(sigma[x] for x in t)))
    groups=defaultdict(list)
    for i in range(m):
        for b in range(m):
            if b not in (i,edge(i)):groups[bucket(i,b)].append((i,b,b))
    if max(map(len,groups.values()))>width:return
    chosen={}
    def augment(i,seen):
        for k in range(m):
            if k in (i,edge(i)):continue
            t=bucket(i,k)
            if m>=16 and len(groups[t])!=1:continue
            for lane in range(len(groups[t]),width):
                key=t,lane
                if key in seen:continue
                seen.add(key)
                if key not in chosen or augment(chosen[key][0],seen):
                    chosen[key]=(i,edge(i),k)
                    return True
        return False
    if not all(augment(i,set()) for i in range(m)):return
    for (t,j),v in chosen.items():groups[t].append(v)
    return groups

@lru_cache(None)
def layout(m):
    demand(m==8 or m>=16 and m%2==0,'supports 8 or even m>=16')
    if m==8:
        for width in (2,3,4):
            for sigma in matchings(list(range(8))):
                groups=attempt(m,sigma,width)
                if groups:break
            if groups:break
    else:
        sigma={}
        for i in range(m//2):
            j=(2*i+3)%m
            sigma[2*i]=j;sigma[j]=2*i
        width=2
        groups=attempt(m,sigma,width)
    demand(groups and max(map(len,groups.values()))==width,'incidence')
    f={};r=0
    for i in range(m):
        if i not in f:
            f[i]=r;f[sigma[i]]=m-1-r;r+=1
    demand(len(set(f.values()))==m,'root permutation')
    rows={}
    used=set()
    for t,items in groups.items():
        for lane,(i,b,k) in enumerate(sorted(items)):
            a=f[i];v=f[b];x=f[(i+1)%m]
            S=tuple(sorted((a,x,f[k])))
            T=tuple(sorted(m-1-y for y in S))
            demand(a in S and v in S and len(set(S))==3 and T!=S,'invalid carrier')
            key=(lane,min(S,T))
            demand(key not in used,'conjugate overlap')
            used.add(key)
            rows[a,v]=(3+lane,S)
    demand(len(rows)==m*(m-1),'missing repeats')
    return rows,width,{f[i]:f[(i+1)%m] for i in range(m)},[sigma[i] for i in range(m)]

def packing(plan,stage):
    from five_label_packing import packing as old
    if stage in (0,3):return old(plan,stage)
    rows,width,_,_=layout(plan.m)
    idx=plan.indices[3];positions={}
    for (a,) in plan.sets[1]:
        for pair in plan.sets[2]:
            if a in pair:
                b=pair[0] if pair[1]==a else pair[1]
                h,t=rows[a,b]
            else:
                t=tuple(sorted((a,*pair)));h=t.index(a)
            key=((a,),pair) if stage==1 else (pair,(a,))
            positions[key]=(h,idx[t])
    return list(range(3+width)),positions

def structural(m):
    rows,width,f,sigma=layout(m)
    # All repeated (a,{a,b}) and ({a,c},a) carriers contain both a and f[a].
    demand(all({a,b,f[a]}<=set(t) for (a,b),(_,t) in rows.items()),'sharing')
    return dict(m=m,N=comb(m,3),sigma=sigma,repeat_counts=dict(Counter(i for i,t in rows.values())),
                legal_lanes=6+width,formal_labels=3+width,repeated=len(rows))

def circuit(m,roots,conjugate,direction):
    import sparse_edge_compiler as se
    plan=se.StagedExterior(m,3)
    S=np.asarray(plan.sets[3]);N=len(S)
    demand(np.array_equal(S[conjugate],m-1-S[:,::-1]),'unexpected root ordering')
    demand(max(abs(roots[::-1]-roots.conjugate()))<1.e-10,'conjugate pairs')
    ext=roots.dtype.itemsize>16
    rm=np.sqrt(np.longdouble(m)) if ext else np.sqrt(m)
    V=roots[:,None]**np.arange(m)/rm
    U=(se.inverse_root_vandermonde(roots)*rm if ext else np.linalg.inv(V)) if direction=='forward' else V
    z=roots[S];delta=(z[:,1]-z[:,0])*(z[:,2]-z[:,0])*(z[:,2]-z[:,1])/rm**3
    J=np.where(np.arange(N)<conjugate,1j,-1j)
    row=lambda G,d:G.multiply(np.asarray(d)[:,None]).tocsr()
    col=lambda G,d:G.multiply(np.asarray(d)[None,:]).tocsr()
    def lanes(label):
        return (2*label,2*label+1) if label<3 else (label+3,None)
    result=[]
    for a in range(3):
        with patch.object(se,'packing',packing):raw=se.sparse_stage_blocks(plan,U,a)
        blocks={}
        def add(o,i,G):
            if o is None or i is None:return
            G=G.tocsr();G.eliminate_zeros()
            if G.nnz:blocks[o,i]=G if (o,i) not in blocks else blocks[o,i]+G
        for (ol,il),G in raw.items():
            x,y=lanes(il);u,v=lanes(ol)
            if direction=='forward' and a==0:G=col(G,delta)
            if direction=='backward' and a==2:G=row(G,1/delta)
            gp,gm=se.real_sparse(G,conjugate)
            if v is None:gp=2*gp  # sparse destination is z + conjugate(z)
            if a==0 and direction=='forward':
                add(u,0,gp);add(v,0,gm)
            elif a==0:
                # The full real output is doubled on sparse destination lanes.
                if v is None:gm=2*gm
                add(u,0,(gp+col(gm,J))*.5);add(u,1,(gp-col(gm,J))*.5)
                add(v,0,(gm-col(gp,J))*.5);add(v,1,(gm+col(gp,J))*.5)
            elif a==2 and direction=='forward':
                add(0,x,gp+row(gm,J));add(0,y,-gm+row(gp,J))
                add(1,x,gp-row(gm,J));add(1,y,-gm-row(gp,J))
            elif a==2:
                add(0,x,gp);add(0,y,-gm)
            else:
                add(u,x,gp);add(u,y,-gm if v is not None else -2*gm)
                add(v,x,gm);add(v,y,gp)
        result.append(blocks)
    return result


