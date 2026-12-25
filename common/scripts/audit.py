"""Validate compact records offline. This does not create publication tables."""
import argparse,csv,json,math,pathlib,statistics
from collections import defaultdict
from crypt_results import merge_clients,labels
p=argparse.ArgumentParser()
p.add_argument('--complete',action='store_true',help='require one commit for every planned job')
args=p.parse_args()
if not __debug__: raise RuntimeError('Checks require normal Python mode')
base=pathlib.Path(__file__).resolve().parents[1]/'results'
root=base/'raw'
groups={'main':'std15 rs64 fit16 wide16 rs74 j850 ck10 rs10','basic':'ck10 rs10','allocation':'rs_cut rs_uniform rs_equal rs_round','ablation':'rs_digits rs_diagonal rs_moves rs_weights'}
expected={(g,c,i) for g,s in groups.items() for c in s.split() for i in range(1,11)}
assert len(expected)==180
def read(d,file):
    return json.loads((d/(file+'.json')).read_text())
def export(name,rows):
    dest=base/(name+'.csv')
    tmp=dest.with_suffix('.tmp')
    with tmp.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(dict.fromkeys(k for r in rows for k in r)))
        w.writeheader()
        w.writerows(rows)
    tmp.replace(dest)
seen=set()
pub=defaultdict(set)
vectors={}
rounds=[];timers=[];costs=[];pairs=[];alerts=[];basic=[]
for f in sorted(root.glob('*/*/success.json')):
    d=f.parent
    a=read(d,'success')
    g,c,i=d.parent.name,a['case'],a['seed']
    k=(g,c,i)
    assert d.name==f'{c}-{i}' and k in expected and k not in seen,k
    seen.add(k)
    h=dict(batch=g,profile=c,seed=i)
    jobs=read(d,'processes')
    assert jobs and all(j['exit']==0 for j in jobs),k
    costs.extend(dict(**h,**j) for j in jobs)
    if g=='basic':
        b=read(d,'measurement')
        assert [x['level'] for x in b['rows']]==[10,5,1],k
        if (root/'main'/d.name/'metrics.json').is_file():assert b['vector']==read(root/'main'/d.name,'metrics')['vector'],k
        if c=='rs10':merge_clients(b,i)
        for x in b['rows']:
            ts=x['times']
            assert math.isclose(ts['Total']['wall_s'],sum(ts[j]['wall_s'] for j in ['Mul','Relin','Rescale']),abs_tol=1e-7),k
            basic.extend(dict(**{**h,'batch':labels.get(j,g) if c=='rs10' else g},level=x['level'],operation=j,**v) for j,v in ts.items())
        continue
    m=read(d,'metrics')
    v=read(d,'vector')
    assert (c,i,3.2,v['hash'])==(m['profile'],m['seed'],m['sigma'],m['vector']),k
    assert vectors.setdefault((i,v['count']),m['vector'])==m['vector'],k
    assert m['public_hash'] not in pub[g,c],k
    pub[g,c].add(m['public_hash'])
    rows=read(d,'intervals')
    for label,field in [('key','key_intervals_s'),('prep','setup_intervals_s'),('core','core_s'),('recurring','recurring_s'),('io','io_and_serialization_s')]:
        assert math.isclose(sum(t['wall_s'] for t in rows if t['purpose']==label),m[field],abs_tol=1e-7),(k,label)
    assert all(math.isfinite(m[x]) for x in ['input_bits','final_bits','rms_bits']),k
    rounds.append(dict(batch=g,**{key:value for key,value in m.items() if key not in ('vector','public_hash')}))
    for t in rows:
        timers.append(dict(**h,**t))
        if t['purpose'] in ['core','recurring','key','prep'] and any(t.get(s) for s in ['in_blocks','out_blocks','major_faults']):
            alerts.append(dict(**h,**t))
    if g in ('allocation','ablation') or c=='j850':
        ref={'allocation':'rs64','ablation':'rs10','main':'rs74'}[g]
        l,r=read(root/'main'/f'{ref}-{i}','pairing'),read(d,'pairing')
        assert all(l[x]==r[x] for x in ['seed','h','vector','public_hash']),k
        if c!='rs_cut':assert l['cipher']==r['cipher'],k
        if c!='j850':assert l['J']==r['J'],k
        else:assert (l['J'],r['J'])==(800,850),k
        agree=read(d,'agreement')['match'] if g=='ablation' else ''
        pairs.append(dict(**h,reference=ref,output_agreement=agree))
        if g=='allocation':
            assert m['retained']+m['restored']==m['both']<=min(m['first'],m['second'])<=m['active'],k
            assert m['active']==(3052 if c=='rs_cut' else 20832),k
status=[]
for g,s in groups.items():
    for c in s.split():
        miss=[i for i in range(1,11) if (g,c,i) not in seen]
        status.append(dict(batch=g,profile=c,committed=10-len(miss),outstanding=' '.join(map(str,miss))))
for name,records in [('coverage',status),('rounds',rounds),('intervals',timers),('processes',costs),('counter_flags',alerts),('basic_operations',basic),('pairing',pairs)]:
    if records:export(name,records)
print('Validated compact commits',len(seen),'of',len(expected),'output mismatches',sum(x['output_agreement'] is False for x in pairs),'negative final precision',sum(m['final_bits']<0 for m in rounds))
if args.complete and seen!=expected:raise SystemExit('Incomplete sample. Review coverage.csv')
