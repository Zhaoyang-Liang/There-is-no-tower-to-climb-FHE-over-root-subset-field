"""Group III operation summaries. No dependency on the pilot or on table formatting."""
import argparse,csv,json,math
from crypt_results import merge_clients
from pathlib import Path
from statistics import mean,stdev
from collections import defaultdict

base=Path(__file__).resolve().parents[1]/'results'
levels=(10,5,1)
profiles={'ck10':('CKKS',65536,1705),'rs10':('Ours',64824,1722)}
client=('Encode','Decode','Encrypt','Decrypt')
ops=client+('Add','MulPlain','Mul','Relin','Rescale','Total')
def read(path):
    return json.loads(path.read_text())
def write(name,rows):
    dst=base/(name+'.csv')
    tmp=dst.with_suffix('.tmp')
    with tmp.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    tmp.replace(dst)
def validate(c,r):
    scheme,N,pq=profiles[c]
    k=r['config']
    assert k['N']==N and abs(k['LogQP']-pq)<.01 and abs(k['LogScale']-35)<.01
    assert k['MainWeight']==128 and k['EphemeralWeight']==0 and r['slots']==32412
    assert tuple(row['level'] for row in r['rows'])==levels
    for row in r['rows']:
        l=row['level']
        assert row['out_level']==l-1 and abs(row['out_logscale']-35)<.01
        assert abs(row['logq']-(46+35*l))<.01
        t=row['times']
        assert set(t)==set(ops)
        assert set(row['bits'])>={'input','rhs','add','plain','product'}
        assert all(math.isfinite(x) for x in row['bits'].values())
        assert all(math.isfinite(t[o]['wall_s']) and t[o]['wall_s']>0 for o in ops)
        for key in t['Total']:
            assert abs(sum(t[o][key] for o in ('Mul','Relin','Rescale'))-t['Total'][key])<1e-7
def summarize(data):
    samples=defaultdict(list)
    quality=[]
    for (c,i),r in sorted(data.items()):
        validate(c,r)
        scheme=profiles[c][0]
        for row in r['rows']:
            l=row['level']
            for op in ops:
                samples[c,l,op].append(row['times'][op]['wall_s'])
            quality.append(dict(profile=c,seed=i,level=l,logq=row['logq'],out_level=row['out_level'],
                out_logscale=row['out_logscale'],**{z+'_bits':row['bits'].get(z) for z in ('input','rhs','add','plain','raw','product')}))
    out=[]
    for l in reversed(levels):
        for c,(method,_,_) in profiles.items():
            if not samples[c,l,'Total']:continue
            for op in ops:
                a=samples[c,l,op]
                assert len(a)==len(samples[c,l,'Total'])
                mean_s=mean(a)
                out.append(dict(profile=c,method=method,level=l,operation=op,n=len(a),complete=int(len(a)==10),
                        mean_s=mean_s,sample_sd_s=stdev(a) if len(a)>1 else None,
                        table_unit='ms',table_mean=1000*mean_s))
    return out,quality
def main(complete):
    data={};messages={}
    for c in profiles:
        for i in range(1,11):
            d=base/'raw/basic'/f'{c}-{i}'
            if not (d/'success.json').exists():continue
            r=read(d/'measurement.json')
            ref=base/'raw/main'/d.name/'metrics.json'
            h=read(ref)['vector'] if ref.is_file() else r['vector']
            assert r['vector']==h==messages.setdefault(i,h)
            if c=='rs10':merge_clients(r,i)
            data[c,i]=r
    if complete:assert len(data)==20
    if not data:return
    out,quality=summarize(data)
    if complete:assert len(out)==60 and len(quality)==60 and all(r['complete'] for r in out)
    write('basic_means',out)
    write('basic_checks',quality)
    print('Basic runs',len(data),'level records',len(quality),'operation summaries',len(out))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with checks enabled')
    p=argparse.ArgumentParser()
    p.add_argument('--complete',action='store_true')
    main(p.parse_args().complete)
