"""Convert audited main data to unrounded inputs for the approved paper layouts."""
from pathlib import Path
import argparse,csv,json,math
from statistics import mean
base=Path(__file__).resolve().parents[1]/'results'
# N, payload, log P, log PQ, input scale, output scale, output level, initial Q, returned Q
settings={
    'std15': (32768,16384,110,860,46,46,1,54,100),
    'rs64': (41664,20832,79,1101,46,46,1,92,92),
    'fit16': (65536,20832,183,1166,34,34,3,60,162),
    'wide16': (65536,32412,677,1699,47,47,3,60,201),
    'rs74': (64824,32412,677,1699,46,46,1,92,92),
    'j850': (64824,32412,677,1699,46,46,1,92,92),
    'ck10': (65536,32412,488,1705,35,35,10,46,396),
    'rs10': (64824,32412,385,1722,46,35,10,92,396)}
rs={'rs64','rs74','j850','rs10'}
def read(name):
    with (base/(name+'.csv')).open(newline='') as f:return list(csv.DictReader(f))
def save(name,rows):
    if not rows:return
    dst=base/(name+'.csv')
    tmp=dst.with_suffix('.tmp')
    with tmp.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    tmp.replace(dst)
def verify(c,i):
    n,s,p,pq,scale,scaleout,l,qi,qo=settings[c]
    d=base/'raw/main'/f'{c}-{i}'
    def obj(name):return json.loads((d/(name+'.json')).read_text())
    assert obj('metrics')['slots']==s
    if c in rs:
        k=obj('keys')
        assert round(k['logP'])==p and round(k['logQ']+k['logP'])==pq
        q=2**46+15
        assert qi==round(2*math.log2(q)) and scale==round(math.log2(q))
        assert n==2*s and qo==round(math.log2(q)+l*scaleout)
        if c=='rs10':
            r=obj('measured')
            assert (r['level'],round(r['logScale']),round(r['logQ']))==(l,scaleout,qo)
        else:assert l==1 and scaleout==scale
    else:
        m=obj('measured')
        cfg=m['configuration']
        assert (cfg['N'],m['active_slots'],round(cfg['LogP']),round(cfg['LogQP']))==(n,s,p,pq)
        assert cfg['LogScale']==scale==scaleout and cfg['OutputLevel']==l
        assert cfg['QBits'][0]==qi and round(cfg['ResidualLogQ'])==sum(cfg['QBits'][:l+1])==qo
        if l==3:assert any(z['Stage']=='drop_to_boundary' for z in m['trial']['Arithmetic'])
def close(a,b,tol=1e-8):
    assert math.isclose(a,b,abs_tol=tol),(a,b)
def run(require):
    means={r['profile']:r for r in read('main_means')}
    calls=read('main_calls')
    runs=read('main_checkpoints')
    if require:assert set(means)==set(settings)
    accepted={(r['profile'],int(r['seed'])) for r in read('rs74_population') if r['eligible_chain']=='1'} if (base/'rs74_population.csv').exists() else set()
    pars=[];perf=[];tf=[];chk=[]
    for c in settings:
        if c not in means:continue
        n,s,p,pq,scale,scaleout,l,qi,qo=settings[c]
        allseeds={int(r['seed']) for r in runs if r['profile']==c}
        if require:assert allseeds==set(range(1,11))
        for i in allseeds:verify(c,i)
        if c!='j850':
            pars.append(dict(profile=c,N=n,logN=math.log2(n),slots=s,logP=p,logPQ=pq,
                            input_scale=scale,output_scale=scaleout,level=l,logQin=qi,logQout=qo,verified_runs=len(allseeds)))
        keep={i for i in allseeds if (c,i) in accepted} if c in ('rs74','j850') else allseeds
        if not keep:
            if require:raise ValueError(f'No valid chain in {c}')
            continue
        x=[r for r in runs if r['profile']==c and int(r['seed']) in keep]
        y=[r for r in calls if r['profile']==c and int(r['seed']) in keep]
        assert len(y)==len(x)*(1 if l==10 else 2)
        assert all(int(a['level'])==l and int(a['slots'])==s and int(a['scale_bits'])==scaleout for a in y)
        assert all(float(a['precision_bits'])>=0 for a in y),f'Investigate negative precision in {c}'
        def avg(rows,k):return mean(float(a[k]) for a in rows)
        hdr=dict(profile=c,committed=len(allseeds),runs=len(x),calls=len(y),complete=int(len(allseeds)==10))
        a=dict(**hdr,**{k:avg(y,k) for k in ('modraise_s','cts_s','evalmod_s','stc_s','total_s','precision_bits','us_per_slot','mbps')},
            **{k:avg(x,k) for k in ('keygen_s','prep_s','key_gib','recurring_s')})
        close(a['total_s'],sum(a[k] for k in ['modraise_s','cts_s','evalmod_s','stc_s'])+avg(y,'unassigned_s'))
        close(a['us_per_slot'],a['total_s']*1e6/s)
        close(a['mbps'],mean(s*l*scaleout*float(z['precision_bits'])/float(z['total_s'])/1e6 for z in y))
        if allseeds==keep:
            for k in a.keys()-hdr.keys():close(a[k],float(means[c][k]))
        perf.append(a)
        if c in rs:
            t=dict(**hdr,**{k:avg(y,k) for k in ('F1_s','F2_s','F3_s','B1_s','B2_s','B3_s')})
            close(a['cts_s'],sum(t[f'F{j}_s'] for j in range(1,4)))
            close(a['stc_s'],sum(t[f'B{j}_s'] for j in range(1,4)))
            tf.append(t)
        b=dict(**hdr,level=l,input_q=qi,input_bits=avg(x,'input_bits'),first_q=qo,first_bits=avg(x,'first_bits'),
            link_q=None if l==10 else (46 if c in rs else qi),link_bits=None if l==10 else avg(x,'link_bits'),
            second_q=None if l==10 else qo,second_bits=None if l==10 else avg(x,'second_bits'))
        close(a['precision_bits'],b['first_bits'] if l==10 else (b['first_bits']+b['second_bits'])/2)
        chk.append(b)
    save('table1_parameters',pars)
    save('table2_performance',perf)
    save('table4_transforms',tf)
    save('table5_checkpoints',chk)
    print('Table inputs checked',len(perf),'profiles.',sum(z['calls'] for z in perf),'calls in conditional summaries.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Checks disabled')
    p=argparse.ArgumentParser()
    p.add_argument('--complete',action='store_true')
    run(p.parse_args().complete)
