"""Generate the experiment from scratch. Seeded research keys, not deployment keys."""
import runtime
runtime.build()
import argparse,json,math,time,copy
from pathlib import Path
from decimal import Decimal,localcontext
import numpy as np
from scipy.sparse import save_npz,load_npz
from sympy import nextprime
from run_streamed_bootstrap import sampler,gadget_count
from run_distributed_bootstrap import save_pickle,input_range
from crt_ntt_ring import CRTNTTRing
from monomial_ring import MonomialRing
from structured_trace import StructuredTraceAlgebra
from capacity_embedding import CapacityEmbedding
from diagnostic_bootstrap import encrypt
from packed_keys import write_rows,PackedKeyRows
from public_root_precision import extended_roots
from sparse_edge_compiler import SparseEdgeCompiler
from orbit122 import circuit
from compile_shared_weights import write_array,verify_map,reuse
from linear_weight_schedule import validate_modulus_schedule
import mpmath as mp
mp.mp.dps=90

def save(p,obj):
    p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,indent=2)+'\n')

def setup(root,smoke=False):
    if (root/'manifest.json').exists():raise FileExistsError('Bundle already initialized; use keys/weights to resume.')
    m=8 if smoke else 64
    if not smoke and np.finfo(np.longdouble).nmant<63:
        raise RuntimeError('Paper parameters require extended precision (Linux x86-64); use --smoke on this machine.')
    q=int(nextprime(2**46));P=int(nextprime(2**144));G=3**80
    p58=288230376151714523;p54=18014398509482143
    Q=q**15*p58**2*p54**4
    A=MonomialRing(CRTNTTRing(m,1));B=StructuredTraceAlgebra(A)
    E=CapacityEmbedding(A);heads=E.select_message_heads(None if smoke else 384)
    if smoke:heads=heads[:len(heads)//2]
    cfg=dict(m=m,k=3,N=A.n,d=B.d,h=32 if smoke else 128,S=len(heads),complex_slot_capacity=A.n//2,
        message_heads=heads.tolist(),q=str(q),Q=str(Q),special=str(P),base=str(G),gadget_rows=gadget_count(Q,G),
        depth=19,qbits=46,special_bits=144,base_power=80,J=800,r=6,degree=127,asin_degree=0,t0=16,seed=102,
        compiler_precision='double' if smoke else 'extended',message_row_norm_max=None if smoke else 384,
        project_undeclared_slots=True,layout='orbit8-r123',
        linear_weight_scales=dict(forward=list(map(str,[p58,p58,p54])),backward=list(map(str,[p54,p54,p54]))))
    # depth counts 6 linear and 13 nonlinear rescaling levels, as in the archived manifest.
    validate_modulus_schedule(cfg)
    for d in ['private','keys','public_maps','weights','distributed']:(root/d).mkdir(parents=True,exist_ok=True)
    rng=sampler(cfg['seed'],'secret');s=np.zeros(A.n,dtype=object);ids=rng.sample(range(A.n),cfg['h'])
    s[ids[:cfg['h']//2]]=1;s[ids[cfg['h']//2:]]=-1
    save(root/'private/secret.json',list(map(int,s)))
    rng=sampler(cfg['seed'],'public-key');mask=np.array([rng.randrange(Q) for _ in range(A.n)],dtype=object)
    error=np.array([math.floor(rng.gauss(0,1)+.5) for _ in range(A.n)],dtype=object)
    write_rows(root/'keys/public',[(A.normalize(-A.multiply(mask,s,Q)+error,Q),mask)],Q,A.n,1)
    roots=E.roots if smoke else extended_roots(m)
    active=np.zeros(A.n);active[heads]=1;active[E.conjugate[heads]]=1
    with localcontext() as ctx:
        ctx.prec=70;gain=str((Decimal(p54)/q).sqrt())
    gain=np.longdouble(gain) if not smoke else float(gain)
    beta=1/(2*np.longdouble('3.1415926535897932384626433832795028841971693993751')) if not smoke else 1/(2*math.pi)
    cfg['stages']={}
    for dr in ['forward','backward']:
        stages=circuit(m,roots,E.conjugate,dr);cfg['stages'][dr]=[]
        for i,blocks in enumerate(stages):
            entries=[]
            for (o,j),mat in sorted(blocks.items()):
                if dr=='forward' and i==2:mat=mat*(gain/(cfg['J']+2))
                if dr=='backward':
                    if i==0:mat=mat*(beta/(2**12))
                    if i==1:mat=mat/(2**12)
                    if i==2:mat=mat.multiply(active[:,None]).tocsr()
                name=f'{dr}-{i}-{o}-{j}';save_npz(root/'public_maps'/f'{name}.npz',mat)
                entries.append(dict(output=o,input=j,name=name))
            cfg['stages'][dr].append(entries)
    save(root/'manifest.json',cfg)
    save(root/'distributed/evaluation-settings.json',dict(fused_switch=True,pair_product=True))
    rr=sampler(cfg['seed'],'messages');slots=np.zeros(A.n,complex)
    for j in heads:slots[j]=complex(rr.uniform(-.3,.3),rr.uniform(-.3,.3));slots[E.conjugate[j]]=slots[j].conjugate()
    pk=PackedKeyRows(root/'keys/public')[0];c=encrypt(A,pk,E.encode(slots,q/cfg['t0']),q,rr)
    ranges=input_range(A,c,s,q,cfg['J']);np.save(root/'private/ideal.npy',slots)
    save_pickle(root/'input.pkl',dict(cipher=c));save(root/'private/input-range.json',ranges)
    print('Prepared',m,A.n,len(heads),'slots',flush=True)

def keys(root,shard=0,shards=1):
    cfg=json.loads((root/'manifest.json').read_text());A=MonomialRing(CRTNTTRing(cfg['m'],1));B=StructuredTraceAlgebra(A)
    B.multiplication_method='toom';s=np.array(json.loads((root/'private/secret.json').read_text()),dtype=object)
    Q,P,G=[int(cfg[k]) for k in ['Q','special','base']];targets=B.phi(s)
    for r in range(shard,B.d+1,shards):
        prefix=root/'keys'/('relin' if r==B.d else f'trace-{r:03}')
        if prefix.with_suffix('.json').exists():continue
        target=A.multiply(s,s,Q) if r==B.d else targets[r];rng=sampler(cfg['seed'],f'evaluation-key-{r}')
        def rows():
            factor=1;M=P*Q
            for _ in range(cfg['gadget_rows']):
                mask=np.array([rng.randrange(M) for _ in range(A.n)],dtype=object)
                error=np.array([math.floor(rng.gauss(0,1)+.5) for _ in range(A.n)],dtype=object)
                yield A.normalize(factor*P*target+error-A.multiply(mask,s,M),M),mask
                factor*=G
        write_rows(prefix,rows(),P*Q,A.n,cfg['gadget_rows']);print('Key',r,flush=True)

def weights(root):
    cfg=json.loads((root/'manifest.json').read_text());E=CapacityEmbedding(CRTNTTRing(cfg['m']))
    roots=extended_roots(cfg['m']) if cfg['compiler_precision']=='extended' else E.roots
    compiler=SparseEdgeCompiler(cfg['m'],roots,E.conjugate,int(cfg['q']),workers=1)
    entries=[e for stages in cfg['stages'].values() for stage in stages for e in stage]
    lookup={(dr,i,e['output'],e['input']):e for dr,stages in cfg['stages'].items() for i,stage in enumerate(stages) for e in stage}
    aliases=[];unique=[]
    for e in entries:
        dr,i,o,j=e['name'].split('-');i,o,j=map(int,[i,o,j])
        # Only the first six lanes are real/imaginary pairs; the remaining lanes are real sparse carriers.
        src=lookup.get((dr,i,o^1,j-1)) if i==1 and j<6 and j%2 and o<6 else None
        if src:
            sign=1 if o%2 else -1
            try:verify_map(root,e,src,sign)
            except ArithmeticError:src=None
        if src:aliases.append((e,src,sign))
        else:unique.append(e)
    for e in unique:
        prefix=root/'weights'/e['name']
        if prefix.with_suffix('.json').exists():continue
        dr,i,*_=e['name'].split('-');i=int(i)
        compiler.q=int(cfg['q']) if dr=='backward' and i==2 else int(cfg['linear_weight_scales'][dr][i])
        t=time.perf_counter();mat=load_npz(root/'public_maps'/(e['name']+'.npz'))
        values,audit=compiler.compile(mat,rounding_basis='monomial',return_basis='monomial',allow_wide=True)
        arrays=values if isinstance(values,dict) else dict(zip(('v','w'),values))
        for label,v in arrays.items():write_array(Path(str(prefix)+'-'+label+'.npy'),np.ascontiguousarray(v))
        audit.update(public_weight_scale=str(compiler.q),seconds=time.perf_counter()-t)
        save(prefix.with_suffix('.json'),audit);print('Weight',e['name'],flush=True)
    for e,src,sign in aliases:
        if not (root/'weights'/(e['name']+'.json')).exists():reuse(root,e,src,sign)
    save(root/'weights-checked.json',dict(total=len(entries),aliases=len(aliases),checked_public_map_equalities=True))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('action',choices=['setup','keys','weights','all']);p.add_argument('--bundle',type=Path,required=True);p.add_argument('--smoke',action='store_true');p.add_argument('--shard',type=int,default=0);p.add_argument('--shards',type=int,default=1)
    a=p.parse_args();root=a.bundle.resolve()
    if not 0<=a.shard<a.shards:raise ValueError('Invalid shard')
    if a.action in ['all','setup']:setup(root,a.smoke)
    if a.action in ['all','keys']:keys(root,a.shard,a.shards)
    if a.action in ['all','weights']:weights(root)
