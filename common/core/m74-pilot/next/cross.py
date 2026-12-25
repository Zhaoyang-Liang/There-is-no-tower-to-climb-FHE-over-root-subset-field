"""One public diagonal serves both outputs in every refresh."""
from pack_input import *
def static_inverse(A,mask,scale):
    E=ExtendedCapacityEmbedding(A)
    b=E.decode(mask[0].astype(object),np.longdouble(scale))
    assert min(abs(b))>1.e-4
    g=1/b
    assert max(abs(g[E.conjugate]-g.conj()))<1.e-9
    return g
def prepare(base,d):
    assert base.is_dir() and not d.exists()
    cfg=json.loads((base/'manifest.json').read_text())
    q=int(cfg['q']);m=cfg['m']
    assert cfg['S']==32412 and m==74 and cfg['t0']==1 and cfg.get('terminal_unit') and cfg['ordinary_entry']
    assert int(cfg['Q'])%(q*q)==0
    A=MonomialRing(Even(m));e=CapacityEmbedding(A);E=ExtendedCapacityEmbedding(A)
    scale=json.loads((base/'maps.json').read_text())['B']['mask_scale']
    t=T()
    g=static_inverse(A,np.load(base/'B4last.npy'),scale)
    w=e.encode(g,np.longdouble(q));peak=max(map(abs,w))
    assert peak<2**63
    public_s=T()-t
    approx=E.decode(w,np.longdouble(q))
    report=dict(public_s=public_s,peak=peak,input_scale=q,input_modulus=str(q*q),
        relative_worst=float(max(abs(approx/g-1))),absolute_worst=float(max(abs(approx-g))),
        same_ciphertext=str(base),gain=float(max(abs(g))),
        gain_min=float(min(abs(g))),scalar=round(scale),scalar_relative=abs(round(scale)/scale-1))
    assert report['relative_worst']<1e-6 and report['scalar_relative']<1e-11
    d.mkdir(parents=True)
    for name in ['keys','evk.json','private','input.pkl','maps.json','B4last.npy','F4.npy','B0.npy',*(f'{s}{j}-matrix.npy' for s in 'FB' for j in range(1,4))]:
        (d/name).symlink_to((base/name).resolve())
    (d/'B4.npy').symlink_to((d/'B4last.npy').resolve())
    np.save(d/'G0.npy',np.asarray(w,np.int64).reshape(1,-1))
    cfg.update(cross=True,message_layout='terminal-cross')
    (d/'manifest.json').write_text(json.dumps(cfg))
    (d/'check.json').write_text(json.dumps(report,indent=2,default=float))
    print('cross',report,flush=True)
if __name__=='__main__':prepare(Path(sys.argv[1]),Path(sys.argv[2]))
