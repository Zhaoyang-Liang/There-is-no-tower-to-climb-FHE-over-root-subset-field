"""Directly generate the residues for D(M)c0 and the balanced digits of c1."""
import math,os,ctypes as c
from functools import lru_cache
from time import perf_counter
import numpy as np
from split_rns import R,fixed,N
from words import extent
@lru_cache(None)
def lib():
    f=c.CDLL('next/en.so')
    f.entry_words.argtypes=[c.c_int]*5+[c.c_void_p]*6
    assert f.start_entry()==N-1
    return f
@lru_cache(32)
def table(ps,Q,G,width):
    lib()
    T=math.prod(ps);assert G%2 and Q%2 and Q<G**2
    assert width in [1,2,3,4,5,16,17]
    radix=[R**j for j in range(width)]+[-(R**width//2)]
    frac=[]
    for n,d in [(T,Q),(1,G)]:
        frac.extend(fixed(n*u,d)for u in radix)
    plan=[]
    for p in ps:
        row=[]
        for n,d in [(T,Q),(1,G),(1,1)]:
            row.extend((n*u//d)*R%p for u in radix)
            row.append(R%p)
        row.append(-G*R%p)
        plan.append(row)
    return tuple(np.asarray(a,np.uint64) for a in (ps,frac,plan))
def convert(stage,inputs,params):
    ps,Q,G=params
    n=len(ps);ni=[1,3,3,2,4,4][stage];d=[1,3,3,1,2,2][stage];w=inputs.shape[-1]
    assert inputs.shape==(ni,2,N,w) and inputs.dtype==np.uint64
    src=np.ascontiguousarray(inputs)
    p,frac,drivers=table(ps,Q,G,w)
    direct=np.empty((n,ni,N),np.uint64)
    raw=np.empty((n,d,2,N),np.uint64)
    status=lib().entry_words(w,stage,ni,n,int(os.getenv('RS_TEAM','48')),
        *(a.ctypes.data for a in (p,frac,drivers,src,direct,raw)))
    if status not in (0,8):raise ValueError('entry_words status '+str(status))
    return status,direct,raw
def args(comp):
    return tuple(comp.ps),int(comp.projection.Q),int(comp.gadget)
def prepare(eng,Q,E,MB,D):
    comp,back=eng.composed,eng.return_comp
    for c,m in [(getattr(comp,'entry',comp),Q),(comp,Q),(back,MB),(back,MB//D),(back.last,MB//D**2)]:
        table(*args(c),extent(m))
def enter(chain,stage,inputs,M,stat):
    comp=chain.back(stage) if stage>=3 else chain.eng.composed
    if stage==0:comp=getattr(comp,'entry',comp)
    if stage in (1,2):
        assert M==comp.Q and comp.gadget>2*comp.skip_peak
    t=perf_counter()
    rc,direct,raw=convert(stage,inputs,args(comp))
    stat.update(input_conversion_s=perf_counter()-t,input_fallback=bool(rc))
    if rc:return None
    if stage==0:W=comp.weights if hasattr(chain.eng.composed,'entry') else comp.weights[1:2]
    elif stage<3:W=comp.weights[stage-1:stage+2]
    else:
        i,j=comp.window[stage];W=comp.weights[i:j]
    assert len(W)==raw.shape[1]
    if os.getenv('RS_AUDIT_ENTRY')=='1':
        op=chain.op
        c,rows,wp=chain.prepared(stage,inputs)
        assert c is comp and W.ctypes.data==wp.ctypes.data
        x=c.projection.direct(inputs[:,0]);op.basis(x,True)
        assert np.array_equal(direct,op.rns(x,c.ps))
        assert np.array_equal(raw,op.rns(rows,c.ps))
    return comp,direct,raw,W
def action(chain,stage,inputs,M,drop,stat):
    batch=enter(chain,stage,inputs,M,stat)
    if batch is None:return None
    comp,src,raw,W=batch
    ev=chain.ev;co=chain.eng.coeff
    m=ev.A.m;lib=co.directlib;ps=comp.ps;nt=len(ps)
    mat=co.tables[stage];no,ni=mat.shape[:2];B=m*(m-1)//2
    assert len(inputs)==ni and ni==src.shape[1] and comp.merge
    a=perf_counter()
    lines=np.empty((nt,no,B,m),np.uint64)
    size=min(B,max(1,math.ceil(ev.threads/(no*nt))))
    def apply(t):
        h,k=divmod(t,size);r,j=divmod(h,no)
        rc=lib.rs_first_direct(m,ni,ps[r],mat[j].ctypes.data,src[r],lines[r,j],B*k//size,B*(k+1)//size)
        assert rc==0
    ev.parallel(apply,nt*no*size)
    stat.update(direct_primes=nt,direct_s=perf_counter()-a,merged_direct=True)
    del src,batch
    return comp.contract(('residues',raw),W,stage,M,stat,perf_counter(),lines=lines,drop=drop)
