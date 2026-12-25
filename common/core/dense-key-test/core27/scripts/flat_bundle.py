"""Three forward coefficient actions plus a pair of public ring products.
The stored Q, q, P, key material and the input to the polynomial stay fixed.
The first lift uses a checked small *public* representative before switching.
"""
from decimal import Decimal,localcontext
import argparse,json,time,os
from pathlib import Path
from itertools import combinations
import numpy as np
import runtime
runtime.build()
import prepare as p
from public_root_precision import extended_roots,inverse_root_vandermonde
from integer_basis import BatchedMonomialBasis
from extended_diagnostic_embedding import ExtendedExteriorPlan
from newton import matrix,vandermonde
from compounds import compile_block,clear_error
from prepare_vm import write

def encode_diagonals(m,z,d,grid):
    from capacity_embedding import TensorExteriorPlan
    plan=ExtendedExteriorPlan(TensorExteriorPlan(m,3))
    T=np.array(list(combinations(range(m),3)))
    delta=vandermonde(z,T)*np.sqrt(np.longdouble(m))**3
    Vi=inverse_root_vandermonde(z)
    schur=np.array([plan.apply(x*delta,Vi) for x in d]).T
    imag=float(abs(schur.imag).max())
    if imag>1e-8:raise ValueError(('diagonal realness',imag))
    basis=BatchedMonomialBasis(m)
    w=basis.to_monomial_columns(schur.real)
    ints=np.rint(w*np.longdouble(grid))
    if not np.isfinite(ints).all() or np.max(abs(ints))>=2**62:raise ValueError('public coefficient range')
    V=z[:,None]**np.arange(m)
    back=basis.to_schur_columns(ints/np.longdouble(grid))
    err=[abs(plan.apply(x,V)/delta-y) for x,y in zip(back.T,d)]
    check=dict(schur_imag=imag,peak_word=int(np.max(abs(ints))),
               absolute=[float(e.max()) for e in err],relative=[float((e/np.maximum(abs(y),1.e-30)).max()) for e,y in zip(err,d)])
    return np.ascontiguousarray(ints.T,dtype=np.int64),check

def materialize(cfg,k1,k2,k3,high=58,guard=0,shared=False,equal=False):
    m=cfg['m'];z=extended_roots(m);T=np.array(list(combinations(range(m),3)))
    assert 0<k1<high<=60 and -16<=k2<=8 and 0<=k3<=24
    U=matrix(m,z,'forward');delta=vandermonde(z,T)
    idx={tuple(row):j for j,row in enumerate(T)}
    bar=np.array([idx[tuple(m-1-row[::-1])] for row in T])
    assert abs(delta+delta[bar].conj()).max()<1e-12
    J=np.where(np.arange(len(T))<bar,1j,-1j)
    E0,E1,D=map(int,cfg['linear_weight_scales']['forward'])
    assert E0==E1 and int(cfg['Q'])%(E0*E1*D)==0
    t=np.longdouble(2)
    matrices=[];checks=[]
    U2=U@U;U3=U2@U
    phase=t**k3
    if equal:
        if shared:raise ValueError('incompatible scalings')
        phase=t**(k1-2*k2)/6
        assert t**(-8)<=phase<=t**24
        common=compile_block(z,U*t**(k2-k1),E0)
        factors=[None,1,1]
    elif shared:
        shift=k1-2*k2-k3-1
        if not 0<=shift<=14:raise ValueError('shared scaling')
        common=compile_block(z,U*t**(k2-k1)/3,E0)
        factors=[None,3,1<<shift]
    for stage in (0,1,2):
        main=(U,U*t**(k2-k1),U/(6*t**k2*phase))[stage]
        grid=[1<<high,E0,E1][stage]
        if (shared or equal) and stage:
            assert max(int(abs(x).max()) for x in common)*factors[stage]<1<<62
            a,b=[x*factors[stage] for x in common]
        else:a,b=compile_block(z,main,grid)
        checks.append(clear_error(z,main,grid,(a,b)))
        if not stage:arr=np.asarray([[a],[b]])
        else:
            bypass=-3*U2*t**k2 if stage==1 else U3/(3*phase)
            u,v=compile_block(z,bypass,grid)
            checks.append(clear_error(z,bypass,grid,(u,v)))
            arr=np.asarray([[a,-b,u],[b,a,v]])
        matrices.append(arr)
    with localcontext() as ctx:
        ctx.prec=70;gain=np.longdouble(str((Decimal(D)/int(cfg['q'])).sqrt()))
    assert 0<=guard<=10
    factor=phase*t**guard*gain/(cfg['J']+2)
    diag,diag_stats=encode_diagonals(m,z,[-1j*J*delta*factor,1j*delta*factor],D)
    return matrices,diag,dict(checks=checks,diagonal=diag_stats)

def make(source,root,k1=18,k2=1,k3=8,high=58,guard=0,shared=False,equal=False):
    start=time.perf_counter()
    assert source!=root and not (root/'manifest.json').exists()
    cfg=json.load(open(source/'manifest.json'))
    assert cfg['layout']=='newton-v1' and not cfg.get('compound_front')
    tables,diag,stats=materialize(cfg,k1,k2,k3,high,guard,shared,equal)
    stats['public_compute_s']=time.perf_counter()-start
    for d in ['weights','distributed','stats']:(root/d).mkdir(parents=True,exist_ok=True)
    for name in ['keys','input.pkl','private','distributed/evaluation-settings.json','standard']:
        loc=root/name;target=source/name if name!='standard' else source
        if loc.is_symlink():assert loc.resolve()==target.resolve()
        else:loc.symlink_to(os.path.relpath(target,loc.parent),target_is_directory=target.is_dir())
    for j,mat in enumerate(tables):np.save(root/f'F{j+1}-matrix.npy',mat,allow_pickle=False)
    np.save(root/'F4.npy',diag,allow_pickle=False)
    cfg['flat']={'k1':k1,'k2':k2,'k3':k3,'bits':high,'drop':high-k1,'guard':guard}
    if equal:
        cfg['flat'].update(main_factors=[None,1,1],equal=True)
        del cfg['flat']['k3']
    if shared:cfg['flat']['main_factors']=[None,3,1<<(k1-2*k2-k3-1)]
    cfg['compound_front']={'source':source.name,'method':'commutator-all-forward-v1'}
    cfg['stages']['forward']=[[],[],[]]
    p.validate_modulus_schedule(cfg)
    write(root/'manifest.json',cfg)
    stats.update(parameters=cfg['flat'],public_including_io_s=time.perf_counter()-start)
    write(root/'stats/flat.json',stats)
    print(json.dumps(stats),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('source',type=Path);a.add_argument('root',type=Path)
    for key,default in [('k1',18),('k2',1),('k3',8),('high',58),('guard',0)]:a.add_argument('--'+key,type=int,default=default)
    a.add_argument('--equal',action='store_true')
    a.add_argument('--shared',action='store_true')
    v=a.parse_args()
    make(v.source.resolve(),v.root.resolve(),v.k1,v.k2,v.k3,v.high,v.guard,v.shared,v.equal)
