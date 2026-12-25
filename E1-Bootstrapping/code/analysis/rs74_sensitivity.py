"""Supplementary Group II views. Keep the all-seed ledger as the primary record."""
from pathlib import Path
from collections import defaultdict
from statistics import mean
import argparse,csv,math
base=Path(__file__).resolve().parents[1]/'results'
series=('rs74','j850')
def read(name):
    with (base/(name+'.csv')).open(newline='') as f:
        return list(csv.DictReader(f))
def save(name,rows):
    f=base/(name+'.csv')
    tmp=f.with_suffix('.tmp')
    with tmp.open('w',newline='') as stream:
        w=csv.DictWriter(stream,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    tmp.replace(f)
def index(name,by_call=False):
    result={}
    for r in read(name):
        if r['profile'] not in series:continue
        key=(r['profile'],int(r['seed']))
        if by_call:key+=(int(r['call']),)
        assert key not in result
        result[key]=r
    return result
def main(require):
    checks=index('main_checkpoints')
    if not checks:
        if require:raise ValueError('Missing Group II data')
        return
    calls=index('main_calls',True)
    diag=index('rs74_diagnostics',True)
    assert set(diag)==set(calls)=={k+(j,) for k in checks for j in (1,2)}
    matched=defaultdict(set)
    if any(c=='j850' for c,i in checks):
        for r in read('rs74_pairs'):matched[int(r['seed'])].add(int(r['call']))
    matched={i for i,s in matched.items() if s=={1,2}}
    assert matched=={i for i in range(1,11) if all((c,i) in checks for c in series)}
    if require:assert len(matched)==10
    valid=set()
    population=[]
    for k in sorted(checks):
        v=[diag[k+(j,)] for j in (1,2)]
        guard=all(int(r['guard_ok']) for r in v)
        negative=any(int(r['negative']) for r in v)
        all10=all(int(r['pass10'])==32412 for r in v)
        if guard and not negative:valid.add(k)
        population.append(dict(profile=k[0],seed=k[1],guard_both=int(guard),negative=int(negative),
            all_slots_both_10bits=int(all10),eligible_chain=int(k in valid)))
    common={i for i in matched if all((c,i) in valid for c in series)}
    out=[]
    for r in population:r.update(paired=int(r['seed'] in matched),paired_eligible=int(r['seed'] in common))
    for c in series:
        for scope,keys in [('all',set(checks)),('eligible',valid),('paired_all',{(c,i) for i in matched}),
                           ('paired_eligible',{(c,i) for i in common})]:
            chosen=sorted(k for k in keys if k[0]==c)
            if not chosen:continue
            x=[checks[k] for k in chosen]
            y=[calls[k+(j,)] for k in chosen for j in (1,2)]
            row=dict(profile=c,scope=scope,runs=len(x),calls=len(y),
                     complete_profile=int(sum(k[0]==c for k in checks)==10),complete_pairing=int(len(matched)==10),
                     guard_or_negative_failures=sum(k not in valid for k in chosen))
            for rows,exclude in [(x,{'seed','profile'}),(y,{'seed','profile','call','scale_bits','level','slots'})]:
                for col in rows[0]:
                    if col in exclude:continue
                    row[col]=mean(float(r[col]) for r in rows) if all(r[col] for r in rows) else None
            assert math.isclose(row['precision_bits'],(row['first_bits']+row['second_bits'])/2,abs_tol=1e-8)
            if scope=='all':
                other=next(z for z in read('main_means') if z['profile']==c)
                for col,val in row.items():
                    if col not in other or col=='profile':continue
                    if val is None:assert other[col]==''
                    else:assert math.isclose(float(other[col]),val,abs_tol=1e-9)
            out.append(row)
    save('rs74_population',population)
    save('rs74_sensitivity',out)
    print('Group II RS paired seeds',len(matched),'eligible pairs',len(common))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    p=argparse.ArgumentParser()
    p.add_argument('--complete',action='store_true')
    main(p.parse_args().complete)
