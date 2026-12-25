"""Use integer intervals for the public coefficient compiler."""
from math import isqrt
from collections import Counter
B=1<<320
def up(x,y):return -((-x)//y)
def rn(x,y):return (x+y//2)//y

def scales(m,last):
    a=[None]*len(m)
    a[-1]=(B*int(last),B*int(last))
    for i in range(len(m)-2,-1,-1):
        l,h=a[i+1]
        lo=isqrt(l*m[i]*B//m[i+1])
        u=up(h*m[i]*B,m[i+1])
        hi=isqrt(u);hi+=int(hi**2<u)
        a[i]=lo,hi
    return a

def build(m,last,source,den):
    s=scales(m,last)
    assert len(m)==14
    aff={};dots=[[] for _ in range(max(r[2] for r in source)+1)]
    level={1:0};used=Counter()
    for kind,key,h,args,anchor in source:
        assert 1<=h<=7 and key not in level
        if kind=='affine':
            terms=[];c=0;lo,hi=s[h-1]
            for i,y in args:
                if i:
                    assert level[i]<h
                    l,u=s[level[i]]
                    a=rn(abs(y)*lo**2,den*B*u)
                    b=rn(abs(y)*hi**2,den*B*l)
                    assert a==b
                    if a:terms.append((i,a if y>0 else -a))
                else:
                    c=rn(y*lo**2,den*B*B)
                    assert c==rn(y*hi**2,den*B*B)
            if anchor is not None:assert level[anchor]==h
            assert 0<len(terms)<14
            aff[key]=(h,terms,c,anchor)
        else:
            assert kind=='dot' and len(args)<=8
            assert len({sign for _,_,sign in args})==1 and args[0][2] in (-1,1)
            for i,j,_ in args:
                assert level[i]==level[j]==h-1
                used.update([i,j])
            c=0
            if isinstance(anchor,float):
                assert anchor==-2.
                l,u=s[h];c=-rn(2*l,B)
                assert c==-rn(2*u,B)
                anchor=None
            if anchor is not None:
                assert anchor in aff and aff[anchor][0]==h and aff[anchor][3] is None
                used[anchor]+=1
            dots[h].append((key,[(i,j) for i,j,_ in args],args[0][2]<0,anchor,c))
        level[key]=h
    assert all(used[k]==1 for k in aff)
    assert all(1<=len(layer)<=4 for layer in dots[1:])
    return s,level,aff,dots

def plan(op):
    from fitted24 import OPS,DEN
    assert op.spec.name in ('rise119','wide119') and op.A.m==64 and op.doubled and op.mergelow
    assert op.join_mode in ('reference','spectral') and op.spec.doubles==6
    return build(op.M,op.S[-1],OPS,DEN)

def evaluate(op,flow,x):
    from words import Pair,Numerator
    s,level,aff,dots=op.factor_plan
    cache={1:x}
    def resolve(k,post=False):
        if k in cache:
            assert not post
            return cache[k]
        h,t,c,anchor=aff[k]
        raw=[(v,cache[i].data) for i,v in t]
        if post:
            assert anchor is None
            return Numerator(raw,c,h)
        m,n=op.M[h-1:h+1]
        z=[] if anchor is None else [(1,cache[anchor].data)]
        op.stats['factor_affines']+=1
        if flow is not None:
            out=flow.drop(raw,flow.ps[h-1],flow.ps[h],c,post=z)
        else:
            out=op.linear(raw,n,constant=c,before=m,num=n,den=m)
            if z:out=op.linear([(1,out)]+z,n)
        return Pair(out,h)
    for h in range(1,len(dots)):
        jobs=[]
        for key,t,minus,an,c in dots[h]:
            terms=[(resolve(i),resolve(j)) for i,j in t]
            post=None if an is None else resolve(an,True)
            jobs.append((terms,minus,post,1,c))
        if flow is None:
            v=[op.mul(t,negative=neg,post=post,post_c=c) for t,neg,post,_,c in jobs]
        else:v=flow.batch(jobs,h-1)
        assert len(v)==len(jobs)
        for (k,*_),z in zip(dots[h],v):
            assert z.l==h
            cache[k]=z
    return cache[23]
