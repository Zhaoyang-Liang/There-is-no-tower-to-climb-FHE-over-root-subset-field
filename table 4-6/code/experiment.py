"""Two bootstraps and square/add, or the F2 comparison, from a freshly prepared bundle."""
import time
PROGRAM_START=time.time()
import runtime
import argparse,json,sys,subprocess,math,copy
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

def dump(path,obj):
    path.parent.mkdir(parents=True,exist_ok=True);path.write_text(json.dumps(obj,indent=2,default=lambda x:x.item())+'\n')

def worker(a):
    runtime.build()
    import numpy as np
    from forward129 import Full,attach129,capture124,tiled_join
    from base123 import evaluator
    from axes122 import layout_flow
    import run_distributed_bootstrap as runner
    from rational127 import evaluate
    from multiply import multiply129
    from resource_sampler import ResourceSampler
    runner.mp.mp.dps=90
    cfg=json.loads((a.bundle/'manifest.json').read_text());values=runner.load_pickle(a.input)
    ev=evaluator(a.bundle,a.threads)
    try:
        # EvalMod uses the original scale schedule. B3 consumes q rather than p54.
        if a.stage==6:ev.cfg=copy.deepcopy(cfg);ev.cfg['linear_weight_scales']['backward'][2]=cfg['q']
        op=Full(ev)
        if a.stage not in [3,7] and not a.baseline:attach129(op)
        mon=ResourceSampler(.5);cpu=time.process_time();begin=time.time()
        if a.stage==7:out={0:multiply129(op,cfg,values[0])}
        elif a.stage==3:out,detail=evaluate(op,cfg,values,'carry')
        elif a.baseline:out,detail=op.layer(a.stage,values)
        else:
            dr,i,*_=layout_flow(cfg)[a.stage];ev.layer_id=dr,i
            entries=[e for e in cfg['stages'][dr][i] if e['output'] in a.labels]
            op.plan.begin(values)
            try:group=capture124(ev,values,entries,a.labels,i)
            finally:op.plan.end()
            out=tiled_join(op,group,runner.weight_scale(ev.cfg,dr,i),{})
        end=time.time();cpu=time.process_time()-cpu;mem=mon.stop()
        runner.save_pickle(a.output,out)
        dump(a.output.with_suffix('.json'),dict(stage=a.stage,labels=sorted(out),threads=a.threads,
            start=PROGRAM_START,compute_start=begin,compute_end=end,end=time.time(),cpu_s=cpu,
            peak_rss_bytes=mem['peak_sampled_process_tree_rss_bytes']))
    finally:ev.close()

def stage(bundle,outdir,inputs,stage_id,jobs=5,baseline=False):
    import run_distributed_bootstrap as runner
    cfg=json.loads((bundle/'manifest.json').read_text())
    if stage_id in [3,7]:groups=[[0,1]] if stage_id==3 else [[0]]
    else:
        dr='forward' if stage_id<3 else 'backward';i=stage_id if stage_id<3 else stage_id-4
        ids=sorted({e['output'] for e in cfg['stages'][dr][i]})
        if baseline:groups=[ids]
        elif stage_id==2:groups=[[i] for i in ids]
        elif stage_id==1 and len(ids)==8:groups=[[0,1],[2,3],[4,5],[6],[7]]
        else:groups=[ids[i:i+2] for i in range(0,len(ids),2)]
    outdir.mkdir(parents=True,exist_ok=True);inp=outdir/'input.pkl';runner.save_pickle(inp,inputs)
    def execute(pair):
        part,labels=pair;out=outdir/f'part-{part}.pkl'
        cmd=[sys.executable,str(Path(__file__).resolve()),'worker','--bundle',str(bundle),'--stage',str(stage_id),'--input',str(inp),'--output',str(out),'--threads',str(2 if baseline else 4),'--labels',*map(str,labels)]
        if baseline:cmd.append('--baseline')
        with (outdir/f'part-{part}.log').open('w') as log:subprocess.run(cmd,check=True,stdout=log,stderr=subprocess.STDOUT)
        return out
    with ThreadPoolExecutor(max_workers=jobs) as pool:files=list(pool.map(execute,enumerate(groups)))
    values={};records=[]
    for f in files:
        chunk=runner.load_pickle(f)
        if values.keys()&chunk.keys():raise ValueError('Duplicate outputs')
        values.update(chunk);records.append(json.loads(f.with_suffix('.json').read_text()))
    row=dict(stage=stage_id,jobs=len(records),compute_s=max(r['compute_end'] for r in records)-min(r['compute_start'] for r in records),
        program_s=max(r['end'] for r in records)-min(r['start'] for r in records),cpu_s=sum(r['cpu_s'] for r in records),
        peak_rss_gib=max(r['peak_rss_bytes'] for r in records)/2**30,start=min(r['start'] for r in records),end=max(r['end'] for r in records))
    dump(outdir/'timing.json',row);print('Completed',outdir.name,round(row['compute_s'],2),'s',flush=True)
    return values,row

def run(a):
    runtime.build()
    import run_distributed_bootstrap as runner
    cfg=json.loads((a.bundle/'manifest.json').read_text());c=runner.load_pickle(a.bundle/'input.pkl')['cipher']
    if a.output.exists():raise FileExistsError('Choose a new output directory to preserve completed runs.')
    a.output.mkdir(parents=True)
    runner.save_pickle(a.output/'input.pkl',dict(cipher=c));rows=[]
    if a.action=='compare':
        v={0:runner.Cipher(c.c0.copy(),c.c1.copy(),int(cfg['Q']))}
        v,_=stage(a.bundle,a.output/'F1',v,0,a.jobs)
        old,b=stage(a.bundle,a.output/'baseline',v,1,1,True)
        new,n=stage(a.bundle,a.output/'optimized',v,1,a.jobs)
        import numpy as np
        assert old.keys()==new.keys()
        for i in old:assert old[i].modulus==new[i].modulus and np.array_equal(old[i].c0,new[i].c0) and np.array_equal(old[i].c1,new[i].c1)
        dump(a.output/'comparison.json',dict(baseline=b,optimized=n,matched_coefficients=2*len(old)*cfg['N']))
        return
    for cycle in [1,2]:
        v={0:runner.Cipher(c.c0.copy(),c.c1.copy(),int(cfg['Q']))};cycle_rows=[]
        for step,name in enumerate(['F1','F2','F3','EvalMod','B1','B2','B3']):
            v,row=stage(a.bundle,a.output/f'cycle-{cycle}'/name,v,step,a.jobs);cycle_rows.append(dict(row,name=name))
        c=v[0];assert c.modulus==int(cfg['q'])**2
        runner.save_pickle(a.output/f'bootstrap-{cycle}.pkl',dict(cipher=c))
        dump(a.output/f'timing-{cycle}.json',dict(stages=cycle_rows,elapsed_s=cycle_rows[-1]['end']-cycle_rows[0]['start']))
        if cycle==1:
            v,_=stage(a.bundle,a.output/'square-add',v,7,1);c=v[0]
            runner.save_pickle(a.output/'square-add.pkl',dict(cipher=c))
    print('Public evaluation complete; run diagnose.py separately to decrypt and measure precision.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('action',choices=['run','compare','worker']);p.add_argument('--bundle',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--jobs',type=int,default=5);p.add_argument('--stage',type=int);p.add_argument('--labels',type=int,nargs='+');p.add_argument('--input',type=Path);p.add_argument('--threads',type=int,default=4);p.add_argument('--baseline',action='store_true')
    a=p.parse_args();a.bundle=a.bundle.resolve();a.output=a.output.resolve()
    if a.action=='worker':worker(a)
    else:run(a)
