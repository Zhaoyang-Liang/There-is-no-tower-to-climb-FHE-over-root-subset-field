"""Deferred inverse for the direct components of an EvalMod product.
The reference uses exactly one rounding of the rational combination,
after adding the full unrounded key product. The fast path certifies
the same result coefficient by coefficient and falls back otherwise.
"""
from types import SimpleNamespace
import math,copy
import numpy as np
from kernels import ensure_primes
from forward129 import check
from relins import round_guard

class Joined:
    def __init__(self,op,guard):
        self.op=op
        check(0<=guard<=64 and len(set(op.L))==len(op.L),'joint plan or key collision')
        self.margin=guard
        self.light=getattr(op.engine.opt,'light_aux',False)
        self.plans={}
        self.projections={}
        cfg=op.cfg['phase_rns']
        pool=ensure_primes(op.A,1<<1590)
        root={p:op.A.schur.kernels[i].omega for i,p in enumerate(pool)}
        if __import__('os').getenv('RS_AUX48')=='1':
            from roots74 import PAIRS48
            root={p:pow(z,2,p) for p,z in PAIRS48 if p not in cfg['primes']}
            pool=list(root)
        border=__import__('os').getenv('RS_BORDER')=='1'
        order=144 if border else 150
        if border or __import__('os').getenv('RS_COMMON_AUX')=='1':
            from roots74 import roots
            root={p:pow(z,3600//order,p) for p,z in roots(60,18,3600) if p not in cfg['primes']}
            pool=list(root)
        for l,(m,n,k) in enumerate(zip(op.M,op.M[1:],op.L)):
            count=len(op.native_map[m])
            assert not border
            native=dict(zip(cfg['primes'],cfg['roots']))
            ps=list(op.native_map[m]);ws=[native[z]for z in ps]
            rise=(op.spec.name in ('rise119','wide119') and l==len(op.L)-1)
            check(m==math.prod(ps) and (m<n<k if rise else n<m) and int(op.cfg['Q'])%k==0,'input factors')
            d=op.rowplans[k].d
            b=384*op.N*6*op.rowplans[k].bound*op.convert.row_sum
            T=m
            if l+1<len(op.L):
                for v in op.native_map[n]:
                    if v not in ps:
                        assert l==8
                        ps.append(v);ws.append(native[v]);T*=v
                assert T%n==0 and len(set(ps))==len(ps)
            # n, not k, multiplies the residual. There is no rounding
            # between P-division and the final rational map.
            if self.light:
                from phase_table import NTT
                check(op.A.m==64 and op.engine.opt.fp_axis,'fast public padding')
                # Keep the smallest valid column count. For that count
                # minimize the number of slow (>50-bit) root tables.
                small=[(p,w) for p,w in NTT[50] if p not in ps]
                large=[(p,root[p]) for p in pool if p not in ps]
                goal=n*b<<guard
                for slots in range(7):
                    found=False
                    for extra in range(slots+1):
                        candidates=small[:slots-extra]+large[:extra]
                        if len(candidates)!=slots or T*math.prod(p for p,_ in candidates)<goal:continue
                        for p,w in candidates:
                            T*=p
                            ps.append(p);ws.append(w)
                        found=True
                        break
                    if found:break
            else:
                for p in pool:
                    if T>=(n*b<<guard):break
                    if p in ps:continue
                    T*=p
                    ps.append(p);ws.append(root[p])
            check(T>=(n*b<<guard) and T%2 and all(pow(w,order,p)==1 and all(pow(w,order//r,p)!=1 for r in (2,3,5) if order%r==0) for p,w in zip(ps,ws)),'joint basis')
            self.plans[k]=SimpleNamespace(m=m,n=n,d=d,b=b,T=T,mult=T//m,ps=ps,ws=ws,count=count)
            self.projections[k]=(T,ps)

    def start(self):
        # relin() uses forward digit transforms and inverse only. Its
        # axes and workspace are unchanged. Combine fixed public factors.
        weights={}
        src=self.op.native_split
        for item in self.plans.values():
            item.kernel=copy.copy(self.op.native_split)
            item.kernel.ps=item.ps
            item.kernel.w=item.ws
            item.kernel.norm=None
            if src.coadd:
                assert self.op.doubled and item.d<=15
                item.kernel.mult=item.mult
                item.kernel.weighted=[]
                for j,p in enumerate(item.ps[:item.count]):
                    key=(p,item.mult%p)
                    if key not in weights:weights[key]=src.weight(j,item.mult)
                    item.kernel.weighted.append(weights[key])
        return dict(weighted_bytes=sum(x.nbytes for x in weights.values()),pad=self.margin,light=self.light,added_bits=[[p.bit_length() for p in a.ps[a.count:]] for a in self.plans.values()],sizes=[len(a.ps) for a in self.plans.values()],
             added_primes=[len(a.ps)-a.count for a in self.plans.values()],
             guard_bits=[round(math.log2(a.T/(a.n*a.b)),2) for a in self.plans.values()])

    def hold(self,rows,k):
        plan=self.plans[k]
        return np.empty((plan.count,rows,2,self.op.native_split.f),np.uint64)

    def round(self,values,k):
        p=self.plans[k]
        return round_guard(self.op,values,p.n,p.T,p.b)

