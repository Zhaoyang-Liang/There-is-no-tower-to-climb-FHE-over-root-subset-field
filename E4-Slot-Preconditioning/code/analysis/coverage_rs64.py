"""Produce the A2 and D summaries without reconstructing unidentified slots."""
import argparse, csv, json, math, statistics
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--complete',action='store_true')
args=p.parse_args()
if not __debug__:raise RuntimeError('Run with assertions enabled')
base=Path(__file__).resolve().parents[1]/'results'
retained=3052
capacity=20832
cases=['rs64','rs_cut','rs_uniform','rs_equal','rs_round']
def write(name, rows):
    out=base/(name+'.csv')
    tmp=out.with_suffix('.tmp')
    with tmp.open('w',newline='') as h:
        w=csv.DictWriter(h,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    tmp.replace(out)
def count(n,a,b):
    assert 0<=a<=n and 0<=b<=n
    lo=max(0,a+b-n)
    hi=min(a,b)
    return lo if lo==hi else None
def record(c,i):
    d=base/'raw'/('main' if c=='rs64' else 'allocation')/f'{c}-{i}'
    if not (d/'success.json').exists():return None
    m=json.loads((d/'metrics.json').read_text())
    raw=json.loads((d/'accuracy.json').read_text())
    n=retained if c=='rs_cut' else capacity
    assert m['slots']==n and m['seed']==i and m['profile']==c
    rule=raw['plan']['rule']
    assert rule['selected']==n
    if c=='rs64':
        assert rule['success'] and math.isclose(rule['cap'],.118)
    else:
        assert rule['variant']==c
        if c in ('rs_cut','rs_uniform'):
            assert rule['min_gain']==rule['max_gain']==1/16
        else:
            assert math.isclose(rule['ideal_mono_envelope'],.118)
            assert math.isclose(rule['min_gain'],rule['max_gain'])==(c=='rs_equal')
        if c!='rs_cut':
            ref=json.loads((base/'raw'/'main'/f'rs64-{i}'/'accuracy.json').read_text())
            assert ref['accuracy']['input']==raw['accuracy']['input'],(c,i)
    x,y=(raw['accuracy'][k] for k in ('first','final'))
    assert math.isclose(y['worst'],m['final_bits'],abs_tol=1e-8)
    a,b=x['pass10'],y['pass10']
    assert (a==n)==(x['worst']>=10) and (b==n)==(y['worst']>=10)
    ok=max(max(z) for z in raw['ranges'].values())<.125
    both=count(n,a,b)
    old=new=None
    if c=='rs64':
        if both==n:old,new=retained,n-retained
        if both==0:old,new=0,0
    else:
        q=raw['coverage']
        assert q['first']==a and q['second']==b and q['active']==n
        assert q['valid_range']==ok
        assert all(q[k]==m[k] for k in q)
        both=q['both']
        assert max(0,a+b-n)<=both<=min(a,b)
        old,new=q['retained'],q['restored']
        assert 0<=old<=retained and 0<=new<=n-retained and both==old+new
        if n==retained:new=None
    return dict(profile=c,seed=i,active=n,input_bits=raw['accuracy']['input']['worst'],
        weighted_bits=raw['accuracy']['weighted']['worst'],first_bits=x['worst'],final_bits=y['worst'],
        passed_first=a,passed_final=b,passed_both=both,retained_both=old,restored_both=new,
        range_ok=int(ok),negative=int(min(x['worst'],y['worst'])<0))
def summarize(c,rows):
    r=dict(profile=c,runs=len(rows),active=rows[0]['active'],complete=int(len(rows)==10))
    for k in ['input_bits','weighted_bits','first_bits','final_bits','passed_first','passed_final','passed_both','retained_both','restored_both']:
        x=[a[k] for a in rows]
        r[k]=statistics.mean(x) if None not in x else None
    r.update(joint_known=sum(a['passed_both'] is not None for a in rows),
             split_known=sum(a['retained_both'] is not None for a in rows),
             range_failures=sum(1-a['range_ok'] for a in rows),
             negative_runs=sum(a['negative'] for a in rows))
    return r
if __name__=='__main__':
    records=[];means=[]
    for c in cases:
        rows=[x for i in range(1,11) if (x:=record(c,i)) is not None]
        if args.complete:assert len(rows)==10,(c,len(rows))
        if not rows:continue
        records.extend(rows)
        means.append(summarize(c,rows))
    if records:
        write('allocation_counts',records)
        write('allocation_means',means)
        print('RS-64 records',len(records),'unknown joint counts',sum(r['passed_both'] is None for r in records))
