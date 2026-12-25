"""Drop the auxiliary projection and convert basis in one pass. The full integer check is retained."""
from functools import lru_cache
import os,ctypes as c,math,numpy as np
from words import extent
from split_rns import fixed,MASK,R,N
from time import perf_counter
ONE=1<<58
@lru_cache(None)
def lib():
    f=c.CDLL('next/lift_words.so')
    f.lift_words.argtypes=[c.c_int]*4+[c.c_void_p]*5+[c.c_uint64]*2+[c.c_void_p]
    assert f.start()==214
    return f
@lru_cache(32)
def table(ps,K,B,b,H=8436):
    lib()
    T=math.prod(ps)
    assert K%B==0 and K%2==1 and 0<B<=K and len(ps)<=48
    assert all(2**47<p<2**48 for p in ps) and H==8436
    def words(v):
        return [(v>>(64*j))&MASK for j in range(extent(B))]
    drivers=[];q=[]
    for p in ps:
        drivers.append([(K//B)*pow(T//p,-1,p)*R%p,*fixed(B,p)])
        q.append(words(B//p))
    edge=2*len(ps)*H
    margin=edge+(K*b*ONE+2*T-1)//(2*T)
    assert 0<=edge<=margin<ONE//2
    return tuple(np.asarray(x,np.uint64)for x in (ps,drivers,q,words(B)))+(margin,edge)
def params(proj,M,drop):
    assert M%drop==0 and proj.Q%M==0
    if proj.lift:assert M==proj.Q
    else:assert drop==proj.drop
    b=proj.early if proj.lift and drop==1 else proj.b
    return tuple(proj.ps),int(proj.Q//drop),int(M//drop),int(b),int(proj.op.convert.row_sum)
def prepare(eng,Q,E,MB,D):
    comp,back=eng.composed,eng.return_comp
    for c,m,d in [(getattr(comp,'entry',comp),Q,1),(comp,Q,E),
                  (back,MB,D),(back,MB//D,D),(back.last,MB//D**2,1)]:
        assert c.projection.T==math.prod(c.ps)
        table(*params(c.projection,m,d))
def fast(data,parts):
    ps,K,B,b,H=parts
    p,f,q,mod,margin,edge=table(*parts)
    nt=len(p);src=np.ascontiguousarray(data);width=extent(B)
    assert src.dtype==np.uint64 and src.shape[0]==nt and src.shape[-1]==N
    blocks=math.prod(src.shape[1:-1]);assert 1<=blocks<=4
    out=np.empty(src.shape[1:]+(width,),np.uint64)
    status=lib().lift_words(width,nt,blocks,int(os.getenv("RS_TEAM","48")),
        *(a.ctypes.data for a in (p,f,q,mod,src)),margin,edge,out.ctypes.data)
    if status not in (0,8):raise ValueError('lift_words status '+str(status))
    return status,out
def finish(proj,data,M,drop,stat):
    t=perf_counter()
    rc,out=fast(data,params(proj,M,drop))
    stat['residue_finish_s']=perf_counter()-t
    stat['residue_fallback']=bool(rc)
    if rc or os.getenv('RS_AUDIT_LIFT')=='1':
        t=perf_counter()
        v=proj.op.recover(np.ascontiguousarray(data),proj.ps,proj.T//2,proj.T)
        ref=proj.finish(v,M,drop)
        if rc:return ref
        assert np.array_equal(out,ref),int(np.count_nonzero(out!=ref))
        stat['reference_s']=perf_counter()-t
    return out
