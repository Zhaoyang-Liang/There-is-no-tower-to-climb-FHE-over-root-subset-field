"""Compile independent blocks, then reuse verified +/- identical middle blocks.

The real/imaginary middle-axis layout is [[G+, -G-], [G-, G+]].
Every reuse also checks the actual public sparse matrices for exact equality.
This does not change any ciphertext operation, key family or rounding rule.
"""
import argparse,fcntl,json,os,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import numpy as np
from scipy.sparse import load_npz
from crt_ntt_ring import CRTNTTRing
from capacity_embedding import CapacityEmbedding
from public_root_precision import extended_roots
from sparse_edge_compiler import SparseEdgeCompiler
from public_integer_weights import array_parts,validate_range_audit
from linear_weight_schedule import entry_scale,validate_weight_scale,validate_modulus_schedule

def plan(cfg):
    unique=[];aliases=[]
    for direction,stages in cfg['stages'].items():
        for stage,entries in enumerate(stages):
            lookup={(e['output'],e['input']):e for e in entries}
            for e in entries:
                o,i=e['output'],e['input']
                if stage==1 and i%2:
                    source=(o-1,i-1) if o%2 else (o+1,i-1)
                    if source not in lookup:raise ValueError('Missing middle-axis counterpart')
                    aliases.append((e,lookup[source],1 if o%2 else -1))
                else:unique.append(e)
    return unique,aliases

def verify_map(root,target,source,sign):
    difference=load_npz(root/'public_maps'/(target['name']+'.npz'))-sign*load_npz(root/'public_maps'/(source['name']+'.npz'))
    difference.eliminate_zeros()
    if difference.nnz:raise ArithmeticError('Public blocks are not exactly sign-identical')

def valid(root,e,cfg):
    prefix=root/'weights'/e['name'];meta=prefix.with_suffix('.json')
    if not meta.exists():return False
    info=json.loads(meta.read_text())
    validate_weight_scale(root,e,cfg)
    for suffix in array_parts(info):
        shape=(cfg['N'],) if suffix.startswith('v') else (cfg['d'],cfg['N'])
        path=Path(str(prefix)+'-'+suffix+'.npy');a=np.load(path,mmap_mode='r',allow_pickle=False)
        if a.shape!=shape or a.dtype!=np.dtype('int64') or path.stat().st_size!=a.offset+a.nbytes:raise ValueError('Invalid completed public weight')
        del a
    if not np.isfinite(info['rounding_matrix_infinity']):raise ValueError('Invalid compiler audit')
    if not validate_range_audit(info):raise ValueError('Invalid public integer range audit')
    return True

def atomic_json(path,info):
    tmp=path.with_suffix('.partial-%d'%os.getpid());tmp.write_text(json.dumps(info,indent=2)+'\n');os.replace(tmp,path)

def write_array(path,value):
    tmp=path.with_suffix('.partial-%d'%os.getpid())
    with tmp.open('wb') as f:np.save(f,value)
    os.replace(tmp,path)

def reuse(root,target,source,sign):
    start=time.perf_counter();verify_map(root,target,source,sign)
    source_info=json.loads((root/'weights'/(source['name']+'.json')).read_text())
    for part in array_parts(source_info):
        original=root/'weights'/(source['name']+'-'+part+'.npy')
        destination=root/'weights'/(target['name']+'-'+part+'.npy')
        if sign==1:
            tmp=destination.with_suffix('.partial-%d'%os.getpid())
            os.link(original,tmp);os.replace(tmp,destination)
        else:
            a=np.load(original,mmap_mode='r',allow_pickle=False)
            if np.any(a==np.iinfo(np.int64).min):raise OverflowError('Cannot negate minimum int64')
            write_array(destination,-a);del a
    info=source_info
    info.update(alias_of=source['name'],alias_multiplier=sign,source_compile_seconds=info['seconds'],
                seconds=time.perf_counter()-start,audit_method='Exact public matrix sign identity and integer-weight reuse')
    atomic_json(root/'weights'/(target['name']+'.json'),info)


