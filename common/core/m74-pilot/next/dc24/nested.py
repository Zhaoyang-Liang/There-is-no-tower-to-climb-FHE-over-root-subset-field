"""Nested public CRT. Guarded projections of the small input use fewer primes."""
from copy import copy
import math,ctypes,os
import numpy as np
from time import perf_counter
from forward129 import check
from front_project import divup

def assemble(comp,data,n,width,blocks,diag,targets):
    # The main block has already been prepared at the outer precision.
    # Generate three blocks directly on a short product, from the very same
    # key row. The entry block is independent. Embed the two bypasses in
    # the outer product by multiplication by R=T/T0.
    t=perf_counter()
    p=comp.projection
    assert comp.depth==2 and [k for k,_ in blocks]==[1,0,3] and p.lift
    u=p.u;Q=p.Q;m=p.op.A.m;ev=comp.ev;E=int(ev.cfg['linear_weight_scales']['forward'][0])
    row=3*16*m**3*6;H=p.op.convert.row_sum;guard=p.meta['guard']
    main=p.meta['main_error_units'];skip=p.meta['skip_error_units']
    y=2*(comp.gadget//2+comp.fulltop)*main
    direct=p.meta['direct']
    T0=1;assert p.b==H*(row*(y+comp.skip_peak*skip)+direct)
    assert os.getenv('RS_SHARED')=='1' and not int(os.getenv('RS_RESIDENT','0'))
    from share_digits import shifts
    a,c=shifts(comp);q=int(ev.cfg['q'])
    assert c%E==0 and comp.skip_peak==(q//2)*max(a,c)
    bypass=(a,c//E)
    peak=(q//2)*max(bypass)
    assert Q%E==0 and p.W%E==0 and peak<comp.skip_peak
    for l,r in enumerate(p.ps,1):
        T0*=r
        R=p.T//T0
        b=H*(row*(y+R*peak*skip)+direct)
        top=max((Q//E)*b,Q*p.early*R)
        if p.T>=top<<guard:break
    assert T0*R==p.T and l<len(p.ps) and p.T>=top<<guard
    p.b=b
    sub=copy(p)
    sub.ps=p.ps[:l];sub.roots=p.roots[:l]
    sub.T=T0;sub.S=T0*u
    sub.b=sub.early
    sub.meta={}
    small=sub.keys(data,n,width)
    resident=False
    assert l==24 and len(p.ps)==33
    entry=np.empty((1,l)+targets.shape[2:],dtype=targets.dtype)
    sub.weights(small,[blocks[1],(1,blocks[0][1])],diag,0,
                Destination({0:targets[0,:l],1:entry[0]}))
    del small
    third=copy(sub);third.Q=Q//E;third.W=p.W//E;third.meta={}
    assert third.S==T0*u and third.Q*ev.ks_special_prime==third.W
    prep=perf_counter()
    rows3=third.keys(data,n,width)
    third.meta['conversion_s']=perf_counter()-prep
    third.weights(rows3,[blocks[2]],diag,0,Destination({0:targets[0,:l],3:targets[3,:l]}))
    del rows3
    p.meta.update(early_projection='factor-E',early_peak=peak,third_wire=third.meta,
        projected_bypass_factors=bypass,third_denominator_bits=third.W.bit_length())
    lib=comp.lib
    lib.fc_embed.argtypes=[ctypes.c_uint64]*2+[ctypes.c_void_p,ctypes.c_size_t]
    def work(i):
        j,h=divmod(i,l);a=targets[j*3,h];q=p.ps[h]
        scale=1
        if os.getenv('RS_SHARED')=='1':
            from share_digits import shifts
            scale=bypass[j]
        assert not lib.fc_embed(q,(R*scale)%q,a.ctypes.data,a.size)
    ev.parallel(work,2*l)
    comp.short=l
    if not resident:
        early=comp.entry=copy(comp)
        early.projection=sub;early.ps=sub.ps;early.roots=sub.roots
        early.weights=entry;early.bound=T0//2
    if os.getenv('RS_SHARED')=='1':
        from share_digits import init
        init(comp)
    comp.allocated=(2*len(p.ps)+(2 if resident else 3)*l)*targets[0,0].nbytes
    p.meta.update(error_bound=b,guard_actual=math.log2(p.T/top),short=l,
       extra_key_conversion=sub.meta,early_bits=T0.bit_length(),
       early_guard=math.log2(T0/(Q*p.early)),skip_guard=math.log2(p.T/((Q//E)*b)),
       allocated_bytes=comp.allocated,setup_short_s=perf_counter()-t)
    print('nested public table',l,'of',len(p.ps),'primes for two bypasses' if resident else 'primes for F1 and two bypasses',
          'guard',p.meta['guard_actual'],'GiB',round(comp.allocated/2**30,3),flush=True)

class Destination:
    """Address three contiguous bank slices without a large extra copy."""
    def __init__(self,ptr):
        self.ptr=ptr;self.shape=(4,)+ptr[0].shape
    def __getitem__(self,index):
        i,j=index
        return self.ptr[i][j]

def install(comp):
    cols=int(os.getenv('RS_RESIDENT','0'))
    if not cols:return
    assert hasattr(comp,'short') and 1<=cols<=74 and not hasattr(comp,'entry')
    ev=comp.ev;p=comp.projection;lib=comp.lib
    z=ctypes.c_uint64;i=ctypes.c_int;b=ctypes.c_void_p
    lib.fc_resident.argtypes=[z,z,b,b,i,i,i]
    lib.fc_contract_resident.argtypes=lib.fc_contract.argtypes+[b,i,i]
    a=perf_counter();nt=len(p.ps)
    extra=comp.cached=np.empty((nt,4,10,cols,10440-2632,6),np.uint64)
    comp.cache_columns=cols
    def install_one(t):
        h,c=divmod(t,2)
        j,bl=divmod(h,10)
        rc=lib.fc_resident(p.ps[j],p.roots[j],comp.weights[1,j].ctypes.data,extra[j].ctypes.data,cols,c,bl)
        check(not rc,'packed frequency cache')
    ev.parallel(install_one,nt*20)
    comp.allocated+=extra.nbytes
    # The entry uses the wide row. The former guard for the narrow
    # entry was conservative for this wider table.
    p.meta.update(entry_primes=nt,early_bits=p.T.bit_length(),early_guard=math.log2(p.T/(p.Q*p.early)),
        guard_actual=math.log2(p.T/max(p.Q*p.early,(p.Q//int(ev.cfg['linear_weight_scales']['forward'][0]))*p.b)),
        cache_cols=cols,allocated_bytes=comp.allocated,cache_bytes=extra.nbytes,cache_build_s=perf_counter()-a)
    print('stored frequency columns',cols,'additional GiB',round(extra.nbytes/2**30,3),'resident forward GiB',round(comp.allocated/2**30,3),flush=True)
