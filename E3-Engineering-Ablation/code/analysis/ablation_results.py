import os
workers=int(os.environ.get('WORKERS',48))
"""Independent accounting from ten-level evaluator timers, with paired C contrasts."""
import argparse,csv,json,math
from pathlib import Path
from statistics import mean,stdev
from collections import defaultdict
base=Path(__file__).resolve().parents[1]/'results'
profiles=('rs10','rs_digits','rs_diagonal','rs_moves','rs_weights')
def read(d,name):return json.loads((d/(name+'.json')).read_text())
def check(x,y):assert math.isclose(x,y,rel_tol=1e-9,abs_tol=1e-7),(x,y)
def save(name,rows):
    if not rows:return
    path=base/(name+'.csv')
    tmp=path.with_suffix('.tmp')
    with tmp.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    tmp.replace(path)
def load(c,i,ref):
    d=base/'raw'/('main' if c=='rs10' else 'ablation')/f'{c}-{i}'
    if not (d/'success.json').exists():return
    m=read(d,'metrics')
    a=read(d,'measured')
    assert a['active']==32412 and a['level']==10 and abs(a['logQ']-396)<.01 and abs(a['logScale']-35)<.01
    phases=defaultdict(float)
    parts=defaultdict(list)
    for x in a['timings']:
        if x['stage']=='Setup':continue
        part=x['part']
        if x['kind']=='offline':
            assert part in ('project_keys','compose_weights')
            parts[part].append(x['wall_s'])
            continue
        assert x['kind'] in ('online','interface')
        stage=x['stage']
        if stage=='conversion' or part=='mod_raise':stage='ModRaise'
        phases[stage]+=x['wall_s']
    assert set(phases)==set('ModRaise F1 F2 F3 EvalMod B1 B2 B3'.split())
    core=sum(phases.values())
    online=[x for x in a['timings'] if x['kind'] in ('online','interface') and x['stage']!='Setup']
    check(core,sum(x['wall_s'] for x in online))
    cpu=sum(x['cpu_s'] for x in online)
    diag={}
    for stage,part in [('conversion','G0'),('F3','diagonal'),('B1','entry'),('B3','mask_and_final_scale')]:
        event=[x for x in online if (x['stage'],x['part'])==(stage,part)]
        assert len(event)==1,(c,i,stage,part)
        diag[part.lower()+'_s']=event[0]['wall_s']
    if c in ('rs_digits','rs_diagonal'):
        count=a['phase_counts'].get('digit_conversion_checked',0)
        assert (count==0 if c=='rs_digits' else count>0),(c,i,count)
    recurring=sum(map(sum,parts.values()))
    check(core,a['totals']['online']['wall_s']+a['totals']['interface']['wall_s'])
    check(core,m['core_s']);check(recurring,m['recurring_s'])
    check(core+recurring,m['measured_online_intervals_s'])
    diff=a['call_span']['wall_s']-core-recurring
    assert diff>=-1e-6
    assert len(parts['project_keys'])==(12 if c=='rs_weights' else 10)
    assert len(parts['compose_weights'])==(13 if c=='rs_weights' else 11)
    cts=sum(phases['F'+str(k)] for k in range(1,4))
    stc=sum(phases['B'+str(k)] for k in range(1,4))
    if c=='rs10':
        x=ref[i]
        for col,v in [('total_s',core),('modraise_s',phases['ModRaise']),('cts_s',cts),
                      ('evalmod_s',phases['EvalMod']),('stc_s',stc)]:
            check(float(x[col]),v)
        same=True
    else:
        agreement=read(d,'agreement')
        matched=read(base/'raw/main'/f'rs10-{i}','measured')
        same=matched['output']==a['output']
        assert agreement['actual']==a['output'] and agreement['reference']==matched['output']
        assert same==agreement['match']
    return dict(profile=c,seed=i,output_match=int(same),core_s=core,modraise_s=phases['ModRaise'],
        cts_s=cts,evalmod_s=phases['EvalMod'],stc_s=stc,keygen_s=m['key_intervals_s'],
        setup_s=m['setup_intervals_s'],recurring_s=recurring,project_s=sum(parts['project_keys']),
        compose_s=sum(parts['compose_weights']),projections=len(parts['project_keys']),
        compositions=len(parts['compose_weights']),call_span_s=a['call_span']['wall_s'],
        unassigned_span_s=diff,precision_bits=m['final_bits'],peak_gib=m['peak_evaluator_gib'],
        core_cpu_s=cpu,core_vm_pct=100*cpu/(workers*core),
        core_in_blocks=sum(x['in_blocks'] for x in online),
        core_out_blocks=sum(x['out_blocks'] for x in online),
        core_major_faults=sum(x['major_faults'] for x in online),**diag)
def main(complete):
    with (base/'main_calls.csv').open(newline='') as f:
        ref={int(r['seed']):r for r in csv.DictReader(f) if r['profile']=='rs10'}
    rows={}
    for c in profiles:
        for i in range(1,11):
            r=load(c,i,ref)
            if r:rows[c,i]=r
    if complete:assert len(rows)==50
    if not rows:return
    pairs=[];summary=[]
    for c in profiles:
        a=[v for (name,i),v in rows.items() if name==c]
        if not a:continue
        b=[rows['rs10',v['seed']] for v in a]
        for v,w in zip(a,b):
            if c!='rs10':
                if v['output_match']:check(v['precision_bits'],w['precision_bits'])
                pairs.append(dict(profile=c,seed=v['seed'],output_match=v['output_match'],
                    **{'delta_'+k:v[k]-w[k] for k in ('core_s','setup_s','recurring_s','modraise_s','cts_s','evalmod_s','stc_s','precision_bits')}))
        mismatches=sum(not v['output_match'] for v in a)
        diff=[v['core_s']-w['core_s'] for v,w in zip(a,b)]
        prep_diff=[v['recurring_s']-w['recurring_s'] for v,w in zip(a,b)]
        summary.append(dict(profile=c,runs=len(a),mismatches=mismatches,
            **{k:mean(v[k] for v in a) for k in a[0] if k not in ('profile','seed','output_match')},
            reference_s=mean(w['core_s'] for w in b),
            paired_delta_s=mean(diff),paired_sd_s=stdev(diff) if len(diff)>1 else None,
            time_ratio=mean(v['core_s'] for v in a)/mean(w['core_s'] for w in b) if not mismatches else None,
            paired_recurring_delta_s=mean(prep_diff),
            paired_recurring_sd_s=stdev(prep_diff) if len(prep_diff)>1 else None,
            core_plus_recurring_s=mean(v['core_s']+v['recurring_s'] for v in a)))
    save('ablation_runs',list(rows.values()))
    save('ablation_pairs',pairs)
    save('ablation_means',summary)
    print('Ten-level RS timing checks',len(rows),'matched controls',len(pairs),'mismatches',sum(r['mismatches'] for r in summary))
    if complete:assert not any(r['mismatches'] for r in summary),'Output mismatch requires review'
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Checks disabled')
    p=argparse.ArgumentParser()
    p.add_argument('--complete',action='store_true')
    main(p.parse_args().complete)
