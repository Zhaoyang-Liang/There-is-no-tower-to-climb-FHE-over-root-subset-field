import os
workers=int(os.environ.get('WORKERS',48))
"""Independent-seed dispersion and resource checks for the main run."""
import argparse,csv,json,math,statistics as st
from collections import defaultdict
from pathlib import Path

base=Path(__file__).resolve().parents[1]/'results'
def load(name):
    with (base/(name+'.csv')).open(newline='') as f:
        return list(csv.DictReader(f))
def output(name,records):
    f=base/(name+'.csv')
    t=f.with_suffix('.tmp')
    with t.open('w',newline='') as stream:
        w=csv.DictWriter(stream,fieldnames=list(records[0]))
        w.writeheader()
        w.writerows(records)
    t.replace(f)
def ident(r):return r['profile'],int(r['seed'])
def number(v):
    x=float(v)
    if not math.isfinite(x):raise ValueError(v)
    return x
def close(x,y):
    if not math.isclose(x,y,rel_tol=1e-8,abs_tol=1e-8):raise ValueError((x,y))
def summary(c,k,vs):
    n=len(vs)
    v=[x for x in vs if x is not None]
    complete=len(v)==n
    return dict(profile=c,metric=k,seeds=n,observed=len(v),
        mean=st.mean(v) if complete else None,sample_sd=st.stdev(v) if complete and n>1 else None,
        median=st.median(v) if complete else None,minimum=min(v) if complete else None,maximum=max(v) if complete else None)
def main(require_all):
    rounds={ident(r):r for r in load('rounds') if r['batch']=='main'}
    means={r['profile']:r for r in load('main_means')}
    calls=defaultdict(list)
    timings=defaultdict(list)
    procs=defaultdict(list)
    for r in load('main_calls'):calls[ident(r)].append(r)
    for r in load('intervals'):
        if r['batch']=='main' and r['purpose'] in ('core','recurring'):timings[ident(r)].append(r)
    for r in load('processes'):
        if r['batch']=='main':procs[ident(r)].append(r)
    assert set(rounds)==set(calls)==set(timings)==set(procs)
    assert set(means)=={k[0] for k in rounds}
    if require_all:assert len(rounds)==80 and len(means)==8
    observations=defaultdict(list)
    resources=[]
    for k,record in sorted(rounds.items()):
        c,i=k
        rows=sorted(calls[k],key=lambda r:int(r['call']))
        assert [int(r['call']) for r in rows]==([1] if c in ('ck10','rs10') else [1,2])
        # A chain shares its key and input. Reduce to a single observation per seed.
        result={}
        for col in ('total_s','modraise_s','cts_s','evalmod_s','stc_s','precision_bits','us_per_slot','mbps'):
            result[col]=st.mean(number(x[col]) for x in rows) if all(x[col] for x in rows) else None
        for col in ('input_bits','final_bits','rms_bits','peak_evaluator_gib','recurring_s','io_and_serialization_s'):
            result[col]=number(record[col])
        for label,source in [('keygen_s','key_intervals_s'),('prep_s','setup_intervals_s')]:
            result[label]=number(record[source])
        close(result['final_bits'],number(rows[-1]['precision_bits']))
        for j,row in enumerate(rows,1):
            result[f'call{j}_bits']=number(row['precision_bits'])
        wall=cpu=0
        for t in timings[k]:
            wall+=number(t['wall_s'])
            cpu+=number(t['cpu_s'])
        close(wall,number(record['measured_online_intervals_s']))
        close(cpu,number(record['online_cpu_s']))
        close(cpu/wall*100/workers,number(record['online_vm_pct']))
        info=dict(profile=c,seed=i,interval_wall_s=wall,interval_cpu_s=cpu,interval_mean_cores=cpu/wall,
                  interval_vm_pct=cpu/wall*100/workers,peak_anon_gib=max(number(t['peak_anon_gib']) for t in procs[k]),
                  peak_anon_mapped_gib=max(number(t['peak_anon_mapped_gib']) for t in procs[k]))
        for field in ('major_faults','in_blocks','out_blocks'):
            info[field]=sum(int(t[field]) for t in timings[k])
        assert bool(int(record['online_io_flag']))==bool(info['major_faults']+info['in_blocks']+info['out_blocks'])
        # Check local error statistics only where the main CKKS chain explicitly records them.
        if c in ('std15','fit16','wide16'):
            a=json.loads((base/'raw/main'/f'{c}-{i}'/'accuracy.json').read_text())
            stages={x['Label']:x for x in a}
            for x in a:
                close(-math.log2(x['Max']),x['MinBits'])
                close(-math.log2(x['RMS']),x['RMSBits'])
            for name in ('bootstrap_1_local','square_add_local','bootstrap_2_local','bootstrap_1_total','bootstrap_2_total'):
                result[name+'_min_bits']=stages[name]['MinBits']
                result[name+'_rms_bits']=stages[name]['RMSBits']
        resources.append(info)
        result.update({f:x for f,x in info.items() if f not in ('profile','seed')})
        observations[c].append(result)
    stats=[]
    for c,values in observations.items():
        expected=means[c]
        assert int(expected['runs'])==len(values)
        for k in values[0]:
            r=summary(c,k,[x[k] for x in values])
            if k in expected and expected[k]:close(number(expected[k]),r['mean'])
            stats.append(r)
    output('main_dispersion',stats)
    output('main_resources',resources)
    print('Checked',len(resources),'seed records and',len(stats),'metric summaries')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable checks')
    p=argparse.ArgumentParser()
    p.add_argument('--complete',action='store_true')
    main(p.parse_args().complete)
