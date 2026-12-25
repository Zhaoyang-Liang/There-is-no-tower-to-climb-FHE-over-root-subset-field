"""Choose a public subset and a slot representation before encrypting, on the VM."""
from check import *
from public_gain import gen,norms,layout
from packed_keys import PackedKeyRows
from run_distributed_bootstrap import load_pickle
import prepare as p,return_bundle,quality
from flat_bundle import encode_diagonals
from time import perf_counter as T
def make(base,d,count,t,name,tag):
    assert d!=base and t>0
    d.mkdir(parents=True,exist_ok=True)
    private=d/'private';private.mkdir(exist_ok=True)
    def link(src,target):
        if target.exists():assert target.resolve()==src.resolve()
        else:target.symlink_to(src.resolve())
    for f in ['keys','evk.json','B0.npy','F4.npy',*(f'{s}{n}-matrix.npy' for s in ('F','B') for n in range(1,4))]:link(base/f,d/f)
    for f in ['secret.json','trial']:link(base/'private'/f,private/f)
    cfg=json.loads((base/'manifest.json').read_text());q=int(cfg['q'])
    m=cfg['m']
    A=MonomialRing(Even(m));e=CapacityEmbedding(A)
    w=norms(e)
    calibrated=name.startswith(('equalize','cascade','observe'))
    h,z,g=layout(e,w,count,'flat' if calibrated else name,t,gen(A.n//2))
    if calibrated:
        assert count*2==A.n
        limit=float(name.split('-')[1]);gain=np.maximum(1,w/limit)
        power=2 if name.startswith('cascade') else 1
        g=gain**(1./power)
        if name.startswith("cascadephase"):
            from scramble import phase_multiplier
            g=g*phase_multiplier(e,"balanced")
    theta=float(w[h].max())
    cfg.update(S=count,t0=t,message_heads=h.tolist(),message_row_norm_max=theta,
               message_layout=name,input_tag=tag,public_selection='lowest paired Schur row norms; ties by index')
    report=dict(m=m,N=A.n,count=count,t=t,name=name,max_norm=theta,max_gain=float(abs(g[h]).max()))
    maps=json.loads((base/'maps.json').read_text());bits=maps['B']['bits']
    D=int(cfg['linear_weight_scales']['backward'][0]);margin=cfg['coefficient_return']['margin_bits']
    scale=np.ldexp(np.longdouble(q)*D*D,-(sum(bits)+margin))
    assert 2**12<scale<2**58
    a=T()
    m,roots,trip,U,delta,bar,J,active=return_bundle.setup(cfg)
    mask,diag=encode_diagonals(m,roots,[active/g],scale)
    if calibrated:
        emb=ExtendedCapacityEmbedding(A)
        lam=emb.decode(mask[0].astype(object),scale)
        assert max(abs(lam* g-1))<.4
        calibrated_gain=1/lam**power
        assert max(abs(calibrated_gain[bar]-calibrated_gain.conj()))<1e-7
        g=calibrated_gain
        report.update(min_weight=float(min(abs(lam))),max_gain=float(abs(g).max()),effective_norm=float(max(w/abs(g))),
                      calibration=float(max(abs(lam**power*g-1))),nominal_max=float(max(gain)))
        if name.startswith('observe'):
            # A ciphertext which still carries the representation g. Return mask is 1.
            mask,diag=encode_diagonals(m,roots,[active],scale)
        np.save(private/'lambda.npy',lam)
    report['mask_setup_s']=T()-a
    maps['B'].update(exit=diag,mask_scale=float(scale))
    np.save(d/'B4.npy',mask)
    if (d/'manifest.json').exists():assert json.loads((d/'manifest.json').read_text())==cfg
    (d/'manifest.json').write_text(json.dumps(cfg))
    (d/'maps.json').write_text(json.dumps(maps,default=float))
    s=np.array(json.load(open(private/'secret.json')),object)
    seed=(private/'trial').read_text().strip()
    np.save(private/'ideal.npy',z);np.save(private/'gain.npy',g)
    a=T();msg=e.encode(g*z,q/t);report['encode_s']=T()-a
    if not (d/'input.pkl').exists():
        pk=PackedKeyRows(d/'keys'/'public')[0]
        a=T();c=p.encrypt(A,pk,msg,q,sampler(seed,'encryption-'+tag))
        report['encrypt_s']=T()-a
        p.save_pickle(d/'input.pkl',dict(cipher=c))
    else:c=load_pickle(d/'input.pkl')['cipher']
    a=T()
    v=phase(A,c,s)
    report.update(mono=float(max(abs(v))/q),schur=float(max(abs(A.to_schur(v)))/q))
    print('input amplitudes',report,flush=True)
    report.update(p.input_range(A,c,s,q,cfg['J']))
    emb=ExtendedCapacityEmbedding(A)
    y=emb.decode(v,np.longdouble(q)/t)
    report.update(measured_input=quality.stats(((y/g-z)[h])),mask_errors=diag)
    report['diagnosis_s']=T()-a
    (d/'check.json').write_text(json.dumps(report,indent=2,default=float))
    print('input ready',report,flush=True)
if __name__=='__main__':make(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],sys.argv[6])
