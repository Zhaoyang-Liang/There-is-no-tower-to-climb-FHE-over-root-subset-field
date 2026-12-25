"""Public coefficient schedule for the return path. Both endpoint plaintext
products are absorbed before a switch or a rescale. The declared projection
and the three original modulus drops are preserved.
"""
import argparse,json,time,os
from pathlib import Path
from itertools import combinations
import numpy as np
import runtime
runtime.build()
from public_root_precision import extended_roots,inverse_root_vandermonde
from flat_bundle import encode_diagonals
from newton import matrix,vandermonde
from compounds import compile_block,clear_error
from prepare_vm import write

def setup(cfg):
    m=cfg['m'];z=extended_roots(m);T=np.array(list(combinations(range(m),3)))
    U=matrix(m,z,'backward');delta=vandermonde(z,T)
    index={tuple(row):i for i,row in enumerate(T)}
    bar=np.array([index[tuple(m-1-row[::-1])] for row in T])
    assert abs(delta+delta[bar].conj()).max()<1e-12
    J=np.where(np.arange(len(T))<bar,1j,-1j)
    active=np.zeros(len(T),np.longdouble)
    h=np.array(cfg['message_heads']);active[h]=1;active[bar[h]]=1
    assert int(active.sum())==len(h)*2
    return m,z,T,U,delta,bar,J,active

def public(cfg,bits=(22,24,24,24)):
    m,z,T,U,delta,bar,J,active=setup(cfg)
    assert len(bits)==4 and min(bits)>=8 and max(bits)<=48
    h0,h1,h2,h3=bits
    D=int(cfg['linear_weight_scales']['backward'][0])
    assert D==int(cfg['linear_weight_scales']['backward'][1])
    q=int(cfg['q'])
    beta=1/(2*np.longdouble('3.141592653589793238462643383279502884'))
    margin_bits=int(cfg.get('coefficient_return',{}).get('margin_bits',24))
    mask_scale=np.ldexp(np.longdouble(q)*D*D,-(margin_bits+sum(bits)))
    assert 2**12<mask_scale<2**58
    # (z/delta) = i/delta (b - i a), a = (y0+y1)/2, b = J (y1-y0)/2.
    plain=1j*beta/delta/2
    entrance,err0=encode_diagonals(m,z,[J*plain,-plain],1<<h0)
    final,err4=encode_diagonals(m,z,[active],mask_scale)
    U2=U@U;U3=U2@U
    arr=[];checks=[]
    def block(A,g):
        p=compile_block(z,A,g)
        checks.append(clear_error(z,A,g,p))
        return p
    for j,h in enumerate((h1,h2,h3)):
        a,b=block(U if j<2 else U/6,1<<h)
        if j==0:R=[[a,-b],[b,a]]
        elif j==1:
            u,v=block(-3*U2,1<<h)
            R=[[a,-b,u,-v],[b,a,v,u]]
        else:
            u,v=block(U3/3,1<<h)
            R=[[a,-b,u,-v]]
        arr.append(np.array(R,dtype=np.int64))
    return arr,entrance,final,dict(entrance=err0,exit=err4,checks=checks,mask_scale=float(mask_scale),bits=list(bits))

def make(source,root,bits,margin_bits=24):
    start=time.perf_counter()
    assert source!=root and not (root/'manifest.json').exists()
    cfg=json.load(open(source/'manifest.json'))
    assert cfg.get('flat') and not cfg.get('coefficient_return') and cfg['project_undeclared_slots']
    assert 24<=margin_bits<=54
    cfg['coefficient_return']=dict(source=source.name,method='coefficient-return-v1',bits=list(bits),margin_bits=margin_bits)
    tables,begin,end,stats=public(cfg,bits)
    stats['margin_bits']=margin_bits
    stats['public_compute_s']=time.perf_counter()-start
    for d in ['weights','distributed','stats']:(root/d).mkdir(parents=True,exist_ok=True)
    for name in ['keys','input.pkl','private','distributed/evaluation-settings.json','standard',
                 'F1-matrix.npy','F2-matrix.npy','F3-matrix.npy','F4.npy']:
        loc=root/name;target=(source/name).resolve()
        assert target.exists(),name
        if loc.is_symlink():assert loc.resolve()==target
        else:loc.symlink_to(os.path.relpath(target,loc.parent),target_is_directory=target.is_dir())
    for j,tab in enumerate(tables):np.save(root/f'B{j+1}-matrix.npy',tab,allow_pickle=False)
    np.save(root/'B0.npy',begin,allow_pickle=False)
    np.save(root/'B4.npy',end,allow_pickle=False)
    cfg['stages']['backward']=[[],[],[]]
    write(root/'manifest.json',cfg)
    stats['public_including_io_s']=time.perf_counter()-start
    write(root/'stats/return.json',stats)
    print(json.dumps(stats),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('source',type=Path);a.add_argument('root',type=Path)
    a.add_argument('--bits',nargs=4,type=int,default=[22,24,24,24])
    a.add_argument('--margin-bits',type=int,default=24)
    v=a.parse_args();make(v.source.resolve(),v.root.resolve(),v.bits,v.margin_bits)
