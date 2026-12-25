"""Per-bundle offline phase accounting and resumable parallel compilation.
Use the authors' setup, key generator, public-map verification, and weight compiler unaltered.
Do not emit any input, ciphertext or key content in reports.
"""
import sys, time, json, os, argparse, math, shutil
from pathlib import Path
from collections import defaultdict
from contextlib import contextmanager
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
import runtime
runtime.build()
import prepare as p
import numpy as np

timers=defaultdict(lambda:[0.,0.,0])
@contextmanager
def clock(k):
    a=time.perf_counter(); b=time.process_time()
    try: yield
    finally:
        c=time.process_time(); d=time.perf_counter()
        timer=timers[k];timer[0]+=d-a;timer[1]+=c-b;timer[2]+=1
def write(path,value):
    temp=path.with_suffix('.tmp-%d'%os.getpid())
    temp.write_text(json.dumps(value,indent=2)+'\n')
    os.replace(temp,path)

def instrument():
    # Capture the producer (including the random draws), not the pack/write consumer.
    real=p.write_rows
    def write_rows(path,rows,*args):
        if path.name=='public':return real(path,rows,*args)
        def timed_rows():
            it=iter(rows)
            while True:
                try:
                    with clock('evk_row_generation'):x=next(it)
                except StopIteration:return
                yield x
        with clock('evk_generate_pack_write'):return real(path,timed_rows(),*args)
    p.write_rows=write_rows

def key_task(task):
    root,j,n=task;timers.clear();instrument()
    with clock('shard_total'):p.keys(root,j,n)
    info=dict(index=j,shards=n,times=dict(timers))
    write(root/'stats'/('keys-%02d.json'%j),info)
    return info
def weight_setup(root):
    global compiler, cfg
    cfg=json.loads((root/'manifest.json').read_text())
    E=p.CapacityEmbedding(p.CRTNTTRing(cfg['m']))
    roots=p.extended_roots(cfg['m']) if cfg['compiler_precision']=='extended' else E.roots
    compiler=p.SparseEdgeCompiler(cfg['m'],roots,E.conjugate,int(cfg['q']),workers=1)

def weight_task(item):
    root,e=item;timers.clear()
    prefix=root/'weights'/e['name']
    if prefix.with_suffix('.json').exists():return None
    dr,i,*_=e['name'].split('-');i=int(i)
    compiler.q=int(cfg['q']) if dr=='backward' and i==2 else int(cfg['linear_weight_scales'][dr][i])
    with clock('read_map'):mat=p.load_npz(root/'public_maps'/(e['name']+'.npz'))
    with clock('compile_with_numerical_audit'):
        values,audit=compiler.compile(mat,rounding_basis='monomial',return_basis='monomial',allow_wide=True)
    arrays=values if isinstance(values,dict) else dict(zip(('v','w'),values))
    with clock('save_array'):
        for label,v in arrays.items():p.write_array(Path(str(prefix)+'-'+label+'.npy'),np.ascontiguousarray(v))
    audit.update(public_weight_scale=str(compiler.q),seconds=timers['compile_with_numerical_audit'][0])
    write(prefix.with_suffix('.json'),audit)
    return dict(block=e['name'],times=dict(timers),storage=sum(v.nbytes for v in arrays.values()))
def weights(root,workers):
    cfg0=json.loads((root/'manifest.json').read_text())
    entries=[e for stages in cfg0['stages'].values() for stage in stages for e in stage]
    lut={(dr,i,e['output'],e['input']):e for dr,stages in cfg0['stages'].items() for i,stage in enumerate(stages) for e in stage}
    aliases=[]; unique=[]
    for e in entries:
        dr,i,o,j=e['name'].split('-');i,o,j=map(int,[i,o,j])
        src=lut.get((dr,i,o^1,j-1)) if i==1 and j<6 and j%2 and o<6 else None
        if src:
            sign=1 if o%2 else -1
            try:p.verify_map(root,e,src,sign)
            except ArithmeticError:src=None
        if src:aliases.append((e,src,sign))
        else:unique.append(e)
    print('weights',len(entries),'unique',len(unique),'aliases',len(aliases),flush=True)
    ctx=get_context('fork')
    with clock('construct_public_compiler'):weight_setup(root)
    with ProcessPoolExecutor(max_workers=workers,mp_context=ctx) as pool:
        for result in pool.map(weight_task,[(root,e) for e in unique],chunksize=1):
            if result:
                write(root/'stats'/('weight-'+result['block']+'.json'),result)
                print('compiled',result['block'],result['storage'],round(result['times']['compile_with_numerical_audit'][0],3),flush=True)
    for e,src,sign in aliases:
        if not (root/'weights'/(e['name']+'.json')).exists():p.reuse(root,e,src,sign)
    write(root/'weights-checked.json',dict(total=len(entries),aliases=len(aliases),checked_public_map_equalities=True))

def setup(root):
    # Hook only offline subroutines. Exclude generation of public and private keys from input sampling.
    real_sampler=p.sampler
    def sampler(*args):
        v=real_sampler(*args)
        label=args[1]
        if label=='secret':clock0.__enter__()
        if label=='public-key':clock1.__enter__()
        return v
    clock0=clock('secret_key_generation');clock1=clock('public_key_generation')
    real_save=p.save
    def save_hook(path,obj):
        if path.name=='secret.json':
            clock0.__exit__(None,None,None)
            with clock('secret_key_io'):return real_save(path,obj)
        return real_save(path,obj)
    p.save=save_hook
    real_write=p.write_rows
    def key_write(path,*args):
        clock1.__exit__(None,None,None)
        with clock('public_key_pack_io'):return real_write(path,*args)
    p.sampler=sampler;p.write_rows=key_write
    for name in ['circuit','save_npz','encrypt','input_range']:
        func=getattr(p,name)
        def hook(*a,_fn=func,_name=name,**kw):
            with clock(_name):return _fn(*a,**kw)
        setattr(p,name,hook)
    p.setup(root,False)
if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('phase',choices=['setup','keys','weights'])
    arg.add_argument('bundle',type=Path)
    arg.add_argument('workers',type=int,nargs='?',default=1)
    a=arg.parse_args();root=a.bundle.resolve();n=a.workers
    (root/'stats').mkdir(parents=True,exist_ok=True)
    free=shutil.disk_usage(root).free
    print('phase',a.phase,'free GiB',free/2**30,'workers',n,flush=True)
    with clock('controller_elapsed_incl_io'):
        if a.phase=='setup':setup(root)
        elif a.phase=='keys':
            with ProcessPoolExecutor(max_workers=n,mp_context=get_context('fork')) as pool:
                list(pool.map(key_task,[(root,j,n) for j in range(n)]))
        else:weights(root,n)
    write(root/'stats'/('phase-'+a.phase+'.json'),dict(workers=n,times=dict(timers)))
    print('completed',a.phase,dict(timers))
