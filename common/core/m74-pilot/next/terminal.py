"""Two public quantized exit masks. Recover an ordinary final output.
Only the construction of the input and the separate range checks use private data.
"""
from pack_input import *
from scramble import phase_multiplier

def gains(A,first,last,scale):
    E=ExtendedCapacityEmbedding(A)
    assert first.shape==last.shape==(1,A.n)
    a,b=[E.decode(x[0].astype(object),np.longdouble(scale)) for x in (first,last)]
    assert min(abs(a))>1e-3 and min(abs(b))>1e-4
    # Resolve the square-root sign using only the public mask a. A small
    # relative error in a*a/b ensures a conjugation-compatible branch.
    assert max(abs(a*a/b-1))<.25
    g1=1/b
    h=np.sqrt(a*a*g1)/a
    g0=h/a
    for x in (h,g0,g1):
        assert max(abs(x[E.conjugate]-x.conj()))<1e-8
    assert max(abs(g0*a/h-1))<1e-14 and max(abs(h*h/g1-1))<1e-14
    return g0,h,g1

def prepare(base,d,cap,t,seedtag):
    assert not d.exists() and base.is_dir()
    cfg=json.loads((base/'manifest.json').read_text());maps=json.loads((base/'maps.json').read_text())
    q=int(cfg['q']);m=cfg['m'];assert cfg['S']==32412 and m==74 and t in (1,2)
    A=MonomialRing(Even(m));e=CapacityEmbedding(A);w=norms(e)
    heads=np.asarray(e.heads)
    assert np.array_equal(heads,np.asarray(cfg['message_heads']))
    z=np.load(base/'private'/'ideal.npy')
    assert len(heads)*2==len(z) and np.all(z[heads]!=0)
    a=T()
    m,roots,trip,U,delta,bar,J,active=return_bundle.setup(cfg)
    scale=np.longdouble(maps['B']['mask_scale'])
    gamma=phase_multiplier(e,'balanced')*np.sqrt(np.maximum(1,w/cap))
    assert np.all(active==1)
    masks,diag=encode_diagonals(m,roots,[1/gamma,1/(gamma*gamma)],scale)
    assert masks.shape==(2,A.n) and masks.dtype==np.int64
    g0,h,g1=gains(A,masks[:1],masks[1:],scale)
    report=dict(slots=len(heads),cap=cap,t=t,mask_setup_s=T()-a,quantization=diag,
        gain0=float(max(abs(g0))),gain1=float(max(abs(g1))),first_output_gain=float(max(abs(h))),
        gain2=1,effective_norm0=float(max(w/abs(g0))),effective_norm1=float(max(w/abs(g1))),
        recurrence=float(max(abs(h*h/g1-1))))
    d.mkdir(parents=True);private=d/'private';private.mkdir()
    for name in ['keys','evk.json','F4.npy','B0.npy',*(f'{s}{j}-matrix.npy' for s in 'FB' for j in range(1,4))]:
        (d/name).symlink_to((base/name).resolve())
    for name in ['secret.json','trial','ideal.npy']:(private/name).symlink_to((base/'private'/name).resolve())
    for name,data in [('B4',masks[:1]),('B4last',masks[1:])]:np.save(d/(name+'.npy'),data)
    maps['B']['exit']=diag
    label='terminal-%d-t%d-%s'%(cap,t,seedtag)
    cfg.update(message_layout='terminal-%d'%cap,input_tag=label,t0=t,terminal_unit=True)
    (d/'manifest.json').write_text(json.dumps(cfg))
    (d/'maps.json').write_text(json.dumps(maps,default=float))
    a=T();msg=e.encode(g0*z,q/t);report['encode_s']=T()-a
    pk=PackedKeyRows(d/'keys'/'public')[0];seed=(private/'trial').read_text().strip()
    a=T();c=p.encrypt(A,pk,msg,q,sampler(seed,'encryption-'+label));report['encrypt_s']=T()-a
    p.save_pickle(d/'input.pkl',dict(cipher=c))
    s=np.asarray(json.loads((private/'secret.json').read_text()),object)
    a=T();y=phase(A,c,s)
    report.update(mono=float(max(abs(y))/q),schur=float(max(abs(A.to_schur(y)))/q))
    report.update(p.input_range(A,c,s,q,cfg['J']))
    report['check_s']=T()-a
    (d/'check.json').write_text(json.dumps(report,indent=2,default=float))
    print('terminal input',report,flush=True)
    assert max(report['mono'],report['schur'])<.125
if __name__=='__main__':prepare(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5])
