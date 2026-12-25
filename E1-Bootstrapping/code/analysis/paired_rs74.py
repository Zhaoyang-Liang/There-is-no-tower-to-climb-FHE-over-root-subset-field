"""Audit numerical outcomes for Group II. The original main averages remain intact."""
import argparse,csv,json,math,statistics
from pathlib import Path
base=Path(__file__).resolve().parents[1]/'results'
profiles={'rs74':800,'j850':850}
def read(d,k):
    return json.loads((d/(k+'.json')).read_text())
def save(name,rows):
    if not rows:return
    file=base/(name+'.csv')
    tmp=file.with_suffix('.tmp')
    with tmp.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    tmp.replace(file)
def inspect(c,i):
    d=base/'raw'/'main'/f'{c}-{i}'
    if not (d/'success.json').exists():return None
    p=read(d,'pairing')
    a=read(d,'accuracy')
    m=read(d,'metrics')
    assert (p['seed'],p['h'],p['J'])==(i,128,profiles[c])
    assert p['public_hash']==m['public_hash'] and p['vector']==m['vector']
    assert (a['N'],a['slots'])==(64824,32412)
    assert [z['cycle'] for z in a['cycles']]==[1,2]
    result=[]
    for v in a['cycles']:
        g=v['guard']
        u=v['output_vs_ideal']
        assert math.isclose(u['minimum_bits'],-math.log2(u['max']),abs_tol=1e-8)
        assert math.isclose(u['rms_bits'],-math.log2(u['rms']),abs_tol=1e-8)
        assert (u['pass10']==a['slots'])==(u['minimum_bits']>=10)
        over=g['max_carry']>p['J']+1e-9
        components_ok=max(g['mono'],g['schur'])<0.125 and g['integrality_error']<1e-9
        assert g['pass']==(components_ok and not over)
        result.append(dict(profile=c,seed=i,J=p['J'],call=v['cycle'],
            max_carry=g['max_carry'],exceeds_J=int(over),guard_ok=int(g['pass']),
            range_and_integrality_ok=int(components_ok),mono=g['mono'],schur=g['schur'],
            integrality_error=g['integrality_error'],input_bits=v['incoming_vs_ideal']['minimum_bits'],
            output_bits=u['minimum_bits'],rms_bits=u['rms_bits'],pass10=u['pass10'],
            negative=int(u['minimum_bits']<0),
            **{k+'_difference_bits':v['ladder'][k]['minimum_bits'] for k in ['sine','forward','evalmod','return']}))
    assert a['passed_both']==all(x['guard_ok'] and x['pass10']==a['slots'] for x in result)
    assert math.isclose(m['final_bits'],result[1]['output_bits'],abs_tol=1e-8)
    return p,result
def main(complete):
    records=[];pairs=[];summaries=[]
    for i in range(1,11):
        left=inspect('rs74',i)
        right=inspect('j850',i)
        for row in (left,right):
            if row:records.extend(row[1])
        if not (left and right):continue
        for field in ('seed','vector','public_hash','cipher','h'):
            assert left[0][field]==right[0][field],(i,field)
        for a,b in zip(left[1],right[1]):
            assert a['call']==b['call']
            if a['call']==1:
                assert a['max_carry']==b['max_carry']
                assert math.isclose(a['input_bits'],b['input_bits'],abs_tol=1e-8)
            pairs.append(dict(seed=i,call=a['call'],carry_800=a['max_carry'],carry_850=b['max_carry'],
                pass_guard_800=a['guard_ok'],pass_guard_850=b['guard_ok'],
                bits_800=a['output_bits'],bits_850=b['output_bits'],
                difference_bits=b['output_bits']-a['output_bits'],
                pass10_800=a['pass10'],pass10_850=b['pass10']))
    if complete:assert len(records)==40 and len(pairs)==20
    for c in profiles:
        for j in (1,2):
            rows=[x for x in records if x['profile']==c and x['call']==j]
            if not rows:continue
            summaries.append(dict(profile=c,call=j,n=len(rows),
                carry_exceedances=sum(x['exceeds_J'] for x in rows),
                other_guard_violations=sum(not x['range_and_integrality_ok'] for x in rows),
                negative_calls=sum(x['negative'] for x in rows),
                all_slots_pass10=sum(x['pass10']==32412 for x in rows),
                mean_output_bits=statistics.mean(x['output_bits'] for x in rows),
                mean_pass10=statistics.mean(x['pass10'] for x in rows)))
    save('rs74_diagnostics',records)
    save('rs74_pairs',pairs)
    save('rs74_outcomes',summaries)
    print('RS-74 calls',len(records),'paired seeds',len(pairs)//2,'exceedances',sum(x['exceeds_J'] for x in records))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with checks enabled')
    p=argparse.ArgumentParser()
    p.add_argument('--complete',action='store_true')
    main(p.parse_args().complete)
