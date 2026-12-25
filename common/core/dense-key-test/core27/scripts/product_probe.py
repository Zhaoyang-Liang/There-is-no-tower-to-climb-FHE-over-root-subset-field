"""Public arithmetic regression with deterministic synthetic coefficient arrays.
No encryption here. All timings are exploratory, including setup competition.
"""
import sys,json,random,time,resource,argparse,os
from pathlib import Path
import runtime
runtime.build()
import online as o
import numpy as np
from collections import Counter
from types import SimpleNamespace
import native
import products122,relin122,rational127
from axes122 import Joint
from base123 import evaluator
from kernels import ensure_primes
from run_distributed_bootstrap import Cipher
from online import stamp,delta,digest

def counter(timers,fn,label):
    def wrapped(*a,**kw):
        t=time.perf_counter()
        try:return fn(*a,**kw)
        finally:timers[label]+=time.perf_counter()-t
    return wrapped

def probe(root,threads,variants,rounds):
    ev=evaluator(root,threads);op=Joint(ev);A=ev.A
    ensure_primes(A,1<<2010)
    sb=Path(ev.sq.path).with_suffix('.bin')
    data=np.fromfile(sb,dtype=np.uint8)
    h=ev.sq.metadata
    assert data.size==len(ev.sq)*2*h['n']*h['width']
    def load(key,rows,work,ps,parallel):
        assert key is ev.sq and int(h['modulus'])%work==0
        return native.convert(op.nat,data[:2*h['width']*rows*A.n],h['width'],work,ps,parallel,workers=min(threads,A.n))
    op.load=load
    M,S,L=rational127.schedule(ev.cfg,'carry');m=M[0]
    rng=random.Random(891)
    def row():return np.asarray([rng.randrange(m)-m//2 for i in range(A.n)],dtype=object)
    x,y=Cipher(row(),row(),m),Cipher(row(),row(),m)
    lib=products122.dot122()
    timers=Counter()
    def trace(target,items):
        for name in items:setattr(target,name,counter(timers,getattr(target,name),name))
    trace(A,['from_schur','normalize'])
    trace(ev,['schur'])
    trace(products122,['residues','reconstruct','dispatch'])
    trace(relin122,['residues','reconstruct','divmod_array'])
    default=A.from_schur
    cache,fast=ev.cache.lib,ev.fast
    tests={}
    for variant in variants:
        if variant=='original':
            tests[variant]=(products122.Products(op,lib),default,{"reconstruct":products122.reconstruct})
        else:
            import products_fast
            tests[variant]=products_fast.configure(variant,op,lib,default,timers)
    print(json.dumps(dict(threads=ev.threads,N=A.n,input_bits=m.bit_length(),versions=variants)),flush=True)
    original={}
    try:
        for label,terms,pair in [('square',[(x,x)],False),('product',[(x,y)],False),('double',[(x,y)],True)]:
            for rep in range(rounds):
                for version in (variants if rep%2==0 else variants[::-1]):
                    prod,A.from_schur,extra=tests[version];timers.clear()
                    products122.reconstruct=relin122.reconstruct=extra["reconstruct"]
                    ev.cache.lib=extra.get("cache",cache);ev.fast=extra.get("fast",fast)
                    pre=stamp()
                    _,result=prod.raw(terms,pair)
                    mid=stamp();summ=dict(timers);timers.clear()
                    cor=prod.sq(result[:,2],m)
                    end=stamp()
                    sig=digest({i:Cipher(a,b,m)for i,(a,b)in enumerate(np.concatenate((result[:,:2],cor)))})
                    if label in original:assert sig==original[label],(version,label,sig)
                    else:original[label]=sig
                    print(json.dumps(dict(version=version,rep=rep,label=label,hash=sig,
                        raw=delta(pre,mid),square_switch=delta(mid,end),raw_details=summ,switch_details=dict(timers),
                        cache=dict(prod.sq.stats))),flush=True)
    finally:ev.close()
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('root',type=Path)
    a.add_argument('--threads',type=int,default=12);a.add_argument('--variants',nargs='+',default=['original'])
    a.add_argument('--rounds',type=int,default=1,choices=range(1,31))
    v=a.parse_args()
    if len(set(v.variants))!=len(v.variants):a.error('duplicate variant')
    probe(v.root.resolve(),v.threads,v.variants,v.rounds)
