"""A single public matrix for all three main slots, including the small lift.
The E divisors remain unchanged. Everything here is public compilation.
"""
from pathlib import Path
import argparse,json,time,os,math
import numpy as np
import runtime
runtime.build()
import prepare as p
from decimal import Decimal,localcontext
from itertools import combinations
from public_root_precision import extended_roots
from newton import matrix,vandermonde
from compounds import compile_block,clear_error
from flat_bundle import encode_diagonals
from prepare_vm import write

def public(cfg,a,guard=4,transfer=0,consistent=False):
    assert 2**34<=a<2**42 and 0<=guard<=10 and 0<=transfer<=16
    E,E1,D=map(int,cfg['linear_weight_scales']['forward'])
    assert E==E1
    m=cfg['m'];z=extended_roots(m);U=matrix(m,z,'forward')
    U2=U@U;U3=U2@U
    A=np.longdouble(a);q=int(cfg['q'])
    b=A*A/E;c=np.longdouble(E)**2/(6*A**3)
    checks=[]
    def block(weight,scale):
        s=compile_block(z,weight,scale)
        checks.append(clear_error(z,weight,scale,s))
        return s
    x,y=block(U,a)
    if consistent:
        # Compute the powers of the actual quantized main operator in
        # root coordinates, avoiding a second independent power model.
        from public_root_precision import inverse_root_vandermonde
        V=z[:,None]**np.arange(m)
        Vi=inverse_root_vandermonde(z)
        actual=(x.astype(np.longdouble).sum(axis=0)+1j*y.astype(np.longdouble).sum(axis=0))/A
        W=V@actual@Vi
        U2=W@W;U3=U2@W
    mats=[np.asarray([[x],[y]])]
    powers=[0]
    for mat,gain in [(-3*U2,A*A),(U3,2*A**3/E)]:
        shift=max(0,int(np.ceil(np.log2(gain)))-58)
        grid=np.ldexp(gain,-shift)
        u,v=block(mat,grid)
        mats.append(np.asarray([[x,-y,u],[y,x,v]]));powers.append(shift)
    T=np.array(list(combinations(range(m),3)))
    idx={tuple(row):j for j,row in enumerate(T)}
    bar=np.array([idx[tuple(m-1-row[::-1])] for row in T])
    J=np.where(np.arange(len(T))<bar,1j,-1j)
    delta=vandermonde(z,T)
    with localcontext() as ctx:
        ctx.prec=70;gain=np.longdouble(str((Decimal(D)/q).sqrt()))
    grid_D=np.longdouble(D)
    if transfer:
        ratio=q**12*D
        target=1<<(606-transfer)
        grid_D*=np.longdouble(str(ratio))/np.longdouble(str(target))
        gain=np.longdouble(1<<50)/q
    if cfg.get('phase_rns'):
        rns=cfg['phase_rns']
        grid_D=np.longdouble(str(int(cfg['Q'])//(E*E)))/np.longdouble(str(rns['moduli'][0]))
        gain=np.longdouble(rns['scales'][0])/q/(1<<guard)
    factor=c*(1<<guard)*gain/(cfg['J']+2)
    diag,err=encode_diagonals(m,z,[-1j*J*delta*factor,1j*delta*factor],grid_D)
    err['effective_grid']=float(grid_D)
    meta=dict(unified=True,main_factors=[1,1,1],skip_shifts=powers,guard=guard,grid=a,
              a=float(A),b=float(b),c=float(c),drop=0,transfer=transfer,consistent=bool(consistent))
    return mats,diag,dict(checks=checks,diagonal=err,parameters=meta)

def make(source,root,a,guard,transfer=0,consistent=False,rns_recipe=None,margin=40):
    t=time.perf_counter();cfg=json.loads((source/'manifest.json').read_text())
    assert source!=root and not (root/'manifest.json').exists()
    assert cfg['layout']=='newton-v1' and not cfg.get('compound_front')
    if rns_recipe:
        import mpmath as mp
        from ratio import choose
        from phase_rns import compile_plan
        tmp=dict(cfg,flat=dict(guard=guard,transfer=transfer),coefficient_return=dict(margin_bits=margin))
        with mp.workdps(90):
            spec=choose(tmp,'complex',8,rns_recipe)
            cfg['phase_rns']=compile_plan(tmp,spec)
    tables,diag,summary=public(cfg,a,guard,transfer,consistent)
    summary['public_compute_s']=time.perf_counter()-t
    for d in ['weights','distributed','stats']:(root/d).mkdir(parents=True,exist_ok=True)
    for name in ['keys','input.pkl','private','distributed/evaluation-settings.json','standard']:
        path=root/name;target=source/name if name!='standard' else source
        if path.is_symlink():assert path.resolve()==target.resolve()
        else:path.symlink_to(os.path.relpath(target,path.parent),target_is_directory=target.is_dir())
    for j,mat in enumerate(tables):np.save(root/f'F{j+1}-matrix.npy',mat,allow_pickle=False)
    np.save(root/'F4.npy',diag,allow_pickle=False)
    cfg['flat']=summary['parameters']
    cfg['compound_front']={'source':source.name,'method':'unified-commutator-v1'}
    cfg['stages']['forward']=[[],[],[]]
    p.validate_modulus_schedule(cfg)
    write(root/'manifest.json',cfg)
    summary.update(public_including_io_s=time.perf_counter()-t)
    write(root/'stats/flat.json',summary)
    print(json.dumps(summary),flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path);parser.add_argument('root',type=Path)
    parser.add_argument('--grid',type=int,default=1<<38);parser.add_argument('--guard',type=int,default=4)
    parser.add_argument('--transfer',type=int,default=0)
    parser.add_argument('--consistent',action='store_true')
    parser.add_argument('--rns-recipe');parser.add_argument('--margin',type=int,default=40)
    v=parser.parse_args();make(v.source.resolve(),v.root.resolve(),v.grid,v.guard,v.transfer,v.consistent,v.rns_recipe,v.margin)

