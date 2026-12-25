"""Use the same quantized operator on all main return edges.
Compile the two skip edges from its actual square and cube."""
from check import *
from public_root_precision import inverse_root_vandermonde
from compounds import compile_block,clear_error
from flat_bundle import encode_diagonals
from return_bundle import setup
def compile_return(cfg,abits=18,skips=(8,31),mask_log=25):
    m,z,T,U,delta,bar,J,active=setup(cfg)
    q=int(cfg['q']);D=int(cfg['linear_weight_scales']['backward'][0])
    margin=int(cfg['coefficient_return']['margin_bits'])
    A=1<<abits
    V=z[:,None]**np.arange(m);Vi=inverse_root_vandermonde(z)
    x,y=compile_block(z,U,A)
    V0=V@((x.astype(np.longdouble).sum(axis=0)+1j*y.astype(np.longdouble).sum(axis=0))/np.longdouble(A))@Vi
    V2=V0@V0;V3=V2@V0
    bgrid=A*A>>skips[0];cgrid=2*A**3>>skips[1]
    assert 1<<24<=bgrid<1<<60 and 1<<21<=cgrid<1<<60
    u,v=compile_block(z,-3*V2,bgrid)
    p,r=compile_block(z,V3,cgrid)
    mats=[np.array([[x,-y],[y,x]]),np.array([[x,-y,u,-v],[y,x,v,u]]),np.array([[x,-y,p,-r]])]
    # Match the earlier 25-bit B4 word for a direct checkpoint replay.
    mask_scale=np.ldexp(np.longdouble(q)*D*D,-(46+108-mask_log))
    entry_grid=np.longdouble(q)*D*D/(np.longdouble(1<<margin)*6*np.longdouble(A)**3*mask_scale)
    assert entry_grid>=2**14
    plain=1j/(4*np.longdouble('3.141592653589793238462643383279502884')*delta)
    ent,diag=encode_diagonals(m,z,[J*plain,-plain],entry_grid)
    checks=[clear_error(z,X,k,a) for X,k,a in [(U,A,(x,y)),(-3*V2,bgrid,(u,v)),(V3,cgrid,(p,r))]]
    meta=dict(consistent=True,main_bits=abits,skip_shifts=[0,*skips],bits=[math.log2(entry_grid),abits,abits,abits],entry_grid=float(entry_grid),mask_scale=float(mask_scale),checks=checks,entrance=diag,normalizing_integer=6)
    return mats,ent,meta
def main(base,dst):
    root=base/'input';out=dst/'input';out.mkdir(parents=True,exist_ok=True)
    assert root.resolve()!=out.resolve()
    for name in ['keys','evk.json','private','input.pkl','F4.npy','F1-matrix.npy','F2-matrix.npy','F3-matrix.npy','B4.npy']:
        u=out/name
        if not u.exists():u.symlink_to((root/name).resolve())
        assert u.resolve()==(root/name).resolve()
    cfg=json.loads((root/'manifest.json').read_text());maps=json.loads((root/'maps.json').read_text())
    t=time.perf_counter()
    mats,ent,meta=compile_return(cfg)
    elapsed=time.perf_counter()-t
    assert abs(meta['mask_scale']/maps['B']['mask_scale']-1)<1.e-12
    meta.update(exit=maps['B']['exit'],public_compile_s=elapsed)
    maps['B']=meta
    cfg['coefficient_return'].update(method='consistent-main',bits=meta['bits'],skip_shifts=meta['skip_shifts'])
    for j,x in enumerate(mats,1):np.save(out/f'B{j}-matrix.npy',x)
    np.save(out/'B0.npy',ent)
    (out/'manifest.json').write_text(json.dumps(cfg))
    (out/'maps.json').write_text(json.dumps(maps,default=float))
    print('calibrated public return',meta['entry_grid'],meta['skip_shifts'],meta['mask_scale'],elapsed,flush=True)
if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]))
