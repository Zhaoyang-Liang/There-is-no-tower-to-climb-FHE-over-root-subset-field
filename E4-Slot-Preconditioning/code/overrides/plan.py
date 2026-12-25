from fiveenv import *
import runtime
runtime.build()
import prepare as p,unified,return_bundle
import numpy as np
from extended_diagnostic_embedding import ExtendedCapacityEmbedding
if small:from policy64 import full,discretize,norms
else:
    from check import Even
    from unify_return import compile_return
    from full_policy import full,norms
    from integer_mask import discretize
cfg=read(d/'manifest.json')
q=int(cfg['q'])
with watch('public_context'):
    A=p.MonomialRing(p.CRTNTTRing(64,1) if small else Even(74))
    e=p.CapacityEmbedding(A);E=ExtendedCapacityEmbedding(A)
    h=e.heads
    assert len(h)==nslots and len(set(h)|set(e.conjugate[h]))==A.n
with watch('front_tables'):
    front,diag,meta=unified.public(cfg,cfg['flat']['grid'],guard=3,transfer=12,consistent=True)
    assert meta['parameters']['skip_shifts']==cfg['flat']['skip_shifts']
with watch('back_tables'):
    b=cfg['coefficient_return']
    if small:
        back,ent,_,bm=return_bundle.public(cfg,tuple(b['bits']))
        D=int(cfg['linear_weight_scales']['backward'][0])
        scale=q*D*D/(1<<(b['margin_bits']+sum(b['bits'])))
    else:
        back,ent,bm=compile_return(cfg,abits=16,skips=(4,25),mask_log=15)
        bm.update(mask_bits=15)
        scale=bm['mask_scale']
        assert bm['skip_shifts']==b['skip_shifts']
with watch('full_slot_plan'):
    target,rule,bounds=full(e)
    variant=os.environ["SERIES"]
    selected=norms(e)[h]<=384
    assert int(selected.sum())==3052
    live=np.ones(e.A.n,dtype=bool)
    if variant=="rs_cut":live=norms(e)<=384
    if variant in ("rs_cut","rs_uniform"):
        target[:]=1/16
    elif variant=="rs_equal":
        # Match the design envelope of the allocated magnitudes, retaining phases.
        magnitude=.118/(.3*np.sqrt(2)*max(bounds[0].sum(axis=0)))
        target=magnitude*target/abs(target)
    elif variant!="rs_round":raise ValueError(variant)
    rule=dict(variant=variant,selected=int(live[h].sum()),min_gain=float(min(abs(target))),max_gain=float(max(abs(target))),
              ideal_mono_envelope=float(.3*np.sqrt(2)*max(bounds[0].T@abs(target[h]))))
    mask,hist=discretize(e,target,scale)
    g=1/E.decode(mask[0].astype(object),np.longdouble(scale))
    raw=e.encode(g,np.longdouble(q))
    offset=A.normalize(e.encode(.05*g*live,np.longdouble(q)),q) if small else None
    cfg.update(t0=1,S=len(h),message_heads=h.tolist(),message_row_norm_max=float(max(norms(e))))
    if small:cfg.update(full64=True,exit_scale=scale)
with watch('public_plan_check'):
    error=float(max(abs(E.decode(raw,np.longdouble(q))/g-1)))
    assert error<1e-6 and max(map(abs,raw))<q
    tables=dict(B0=ent,F4=diag,G0=np.asarray(raw,np.int64).reshape(1,-1),B4=mask)
    for k,v in [('F',front),('B',back)]:
        for j,t in enumerate(v,1):tables[f'{k}{j}-matrix']=t
    if small:tables['offset']=np.asarray(offset,np.int64)
    else:tables['B4last']=mask
with watch('write_tables'):
    write(d/'manifest.json',cfg)
    for k,x in tables.items():np.save(d/(k+'.npy'),x,allow_pickle=False)
    if small:
        for z in ('distributed','standard','weights'):(d/z).mkdir()
        write(d/'distributed/evaluation-settings.json',dict(fused_switch=True,pair_product=True))
    else:write(d/'maps.json',dict(F=meta,B=bm))
with watch('check_tables'):
    sums={k+'.npy':digest((d/(k+'.npy')).read_bytes()) for k in tables}
    if not small:
        ref=read(S/('j850-layout.json' if os.environ['SERIES']=='j850' else 'layout.json'))['files']
        for k,z in sums.items():assert z in ref[k].values(),k
if sys.argv[1:] == ["--tables-only"]:
    print(profile,"checked public tables",len(sums),flush=True);sys.exit()
with watch('read_vector_public'):
    pk=p.PackedKeyRows(d/'keys/public')[0]
    vec=(W/'input.c128').read_bytes()
    z=np.zeros(A.n,complex);z[h]=np.frombuffer(vec,'<c16');z[e.conjugate[h]]=z[h].conj()
    assert len(set(z[h]))==len(h) and np.all(z!=0)
    z[~live]=0
with watch('encode'):msg=e.encode(z,np.longdouble(q))
from diagnostic_bootstrap import Cipher
err=errors('encryption_errors',A.n,2,'encryption_noise')
with watch('encrypt'):
    rng=p.sampler(seed,'encrypt')
    b,a=pk;b=A.normalize(b,q*q);a=A.normalize(a,q*q)
    u=np.array([rng.choice([-1,0,1]) for _ in range(A.n)],dtype=object)
    e0,e1=err.astype(object)
    ct=Cipher(A.normalize(A.multiply(b,u,q*q)+msg+e0,q*q),A.normalize(A.multiply(a,u,q*q)+e1,q*q),q*q)

with watch('write_input'):
    np.save(d/'private/ideal.npy',z)
    p.save_pickle(d/'input.pkl',dict(cipher=ct))
    write(d/'plan.json',dict(slots=nslots,vector=digest(vec),rule=rule,entry_error=error))
write(R/'plan.json',dict(costs=costs,slots=nslots,vector=digest(vec),tables=sums,entry_error=error))

# Only the comparison fingerprints leave the disposable fixture directory.
write(R/'pairing.json',dict(vector=digest(vec),cipher=digest((d/'input.pkl').read_bytes()),
    public_hash=read(R/'keys.json')['public_hash'],seed=i,J=cfg['J'],h=cfg['h']))
