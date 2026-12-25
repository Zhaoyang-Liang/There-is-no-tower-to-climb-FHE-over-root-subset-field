"""Derive one record per bootstrap and one summary per main configuration.

Run after audit.py. An incomplete sample is usable only for diagnostics.
Publication requires both audit.py --complete and this script --complete.
"""
from collections import defaultdict
from pathlib import Path
from statistics import mean
import argparse,csv,json,math

parser=argparse.ArgumentParser()
parser.add_argument('--complete',action='store_true')
options=parser.parse_args()
if not __debug__:raise RuntimeError('Run without -O')
base=Path(__file__).resolve().parents[1]/'results'
cases={'std15':(16384,1,46),'rs64':(20832,1,46),'fit16':(20832,3,34),
       'wide16':(32412,3,47),'rs74':(32412,1,46),'j850':(32412,1,46),
       'ck10':(32412,10,35),'rs10':(32412,10,35)}
def read(d,file):
    return json.loads((d/(file+'.json')).read_text())
def save(name,records):
    fields=list(dict.fromkeys(k for r in records for k in r))
    tmp=base/(name+'.tmp')
    with tmp.open('w',newline='') as file:
        w=csv.DictWriter(file,fieldnames=fields)
        w.writeheader()
        w.writerows(records)
    tmp.replace(base/(name+'.csv'))
def near(x,y,tol=1e-7):
    assert math.isclose(x,y,abs_tol=tol),(x,y)
def payload(c,keys):
    if c in ('rs64','rs74','j850','rs10'):
        N=cases[c][0]*2
        width=math.ceil((keys['logP']+keys['logQ'])/8)
        row=N*width+64 if c=='rs10' else 2*N*width
        return keys['count']*keys['rows']*row
    sizes=[r['Bytes'] for r in keys['storage'] if r['Stage'].endswith(('.bpk_serialize','rlk.bin_serialize'))]
    assert len(sizes)==2 and min(sizes)>0
    return sum(sizes)
def checkpoints(c,a):
    if c=='rs64':
        return [a['accuracy'][k]['worst'] for k in ('input','first','square_add','final')]
    if c in ('rs74','j850'):
        u,v=a['cycles']
        return [r['minimum_bits'] for r in (a['entry_vs_ideal'],u['output_vs_ideal'],v['incoming_vs_ideal'],v['output_vs_ideal'])]
    if c=='rs10':return [a['input']['MinBits'],a['final']['MinBits']]
    if c=='ck10':return [a['MinBits']]
    r={v['Label']:v for v in a}
    seq=[r[k] for k in ('input','bootstrap_1_total','square_add_total','bootstrap_2_total')]
    for x in seq:near(x['MinBits'],-math.log2(x['Max']))
    return [v['MinBits'] for v in seq]
def stages(c,timers,j):
    s=defaultdict(float)
    for r in timers:
        # A8 has a nested parent span for validation only. Other profiles
        # record each transform under the corresponding nested call.
        if r['cycle']==j and r['group'] in (('core',) if c=='rs10' else ('core','nested')):
            s[r['op']]+=r['wall_s']
    def take(k):
        assert k in s,(c,j,k)
        return s[k]
    parts={}
    if c in ('rs64','rs74','j850','rs10'):
        if c=='rs10':
            split=defaultdict(float)
            for k,v in s.items():
                phase,part=k.split('.',1)
                if part=='mod_raise':phase='mod_up'
                split[phase]+=v
            total=sum(s.values())
            s=split
            entry=take('conversion')
        else:
            total=take('bootstrap')
            entry=take('entry_and_timer_residual' if c=='rs64' else 'entry')
        for k in ('F1','F2','F3','B1','B2','B3'):
            parts[k+'_s']=take('F1_excluding_entry_and_lift' if k=='F1' and c in ('rs74','j850') else k)
        lift=take('mod_up')
        em=take('EvalMod')
        cts=sum(parts[f'F{i}_s'] for i in (1,2,3))
        stc=sum(parts[f'B{i}_s'] for i in (1,2,3))
    else:
        total=take('bootstrap' if c=='ck10' else f'Bootstrap{j}')
        entry=take('pack')+take('unpack')
        lift=take('scale_down')+take('mod_up')
        cts=take('coeffs_to_slots')
        em=take('evalmod_concurrent')
        stc=take('slots_to_coeffs')
    gap=total-entry-lift-cts-em-stc
    assert min(total,lift,cts,em,stc)>0 and abs(gap)<.015,(c,j,gap)
    return dict(total_s=total,modraise_s=entry+lift,entry_s=entry,lift_s=lift,
                cts_s=cts,evalmod_s=em,stc_s=stc,unassigned_s=gap,**parts)
calls=[];runs=[];summary=[]
for c,(slots,L,scale) in cases.items():
    for i in range(1,11):
        d=base/'raw/main'/f'{c}-{i}'
        if not (d/'success.json').exists():continue
        m=read(d,'metrics')
        assert (m['profile'],m['seed'],m['slots'])==(c,i,slots)
        t=read(d,'intervals')
        bs=checkpoints(c,read(d,'accuracy'))
        if c=='ck10':bs=[m['input_bits']]+bs
        near(bs[0],m['input_bits']);near(bs[-1],m['final_bits'])
        assert len(bs)==(2 if L==10 else 4) and all(map(math.isfinite,bs))
        size=payload(c,read(d,'keys'))
        if c=='rs64':assert read(d,'offline')['key_bytes']==size
        link=sum(r['wall_s'] for r in t if r['op'] in ('SquareAdd','square-add'))
        assert (link==0)==(L==10)
        amounts=[]
        for j,bits in enumerate(bs[1::2],1):
            costs=stages(c,t,j)
            T=costs['total_s'];amounts.append(T)
            calls.append(dict(profile=c,seed=i,call=j,slots=slots,level=L,scale_bits=scale,**costs,
                precision_bits=bits,us_per_slot=T*1e6/slots,
                mbps=slots*L*scale*bits/(1e6*T) if bits>=0 else None))
        near(sum(amounts)+link,m['core_s'],.015)
        runs.append(dict(profile=c,seed=i,input_bits=bs[0],first_bits=bs[1],
                link_bits=bs[2] if L!=10 else None,second_bits=bs[-1] if L!=10 else None,
                final_bits=bs[-1],link_s=link if L!=10 else None,keygen_s=m['key_intervals_s'],
                prep_s=m['setup_intervals_s'],recurring_s=m['recurring_s'],key_gib=size/2**30))
    a=[r for r in runs if r['profile']==c]
    b=[r for r in calls if r['profile']==c]
    if options.complete:assert len(a)==10,(c,len(a))
    if not a:continue
    assert len(b)==len(a)*(1 if L==10 else 2)
    row=dict(profile=c,runs=len(a),calls=len(b),complete=int(len(a)==10),negative_calls=sum(x['precision_bits']<0 for x in b))
    for records in (a,b):
        for k in records[0]:
            if k in ('profile','seed','call','slots','level','scale_bits'):continue
            values=[r[k] for r in records]
            row[k]=mean(values) if None not in values else None
    summary.append(row)
assert runs
save('main_calls',calls);save('main_checkpoints',runs);save('main_means',summary)
print('Profiles, rounds, calls',len(summary),len(runs),len(calls))
print('Maximum stage residual in seconds',max(abs(r['unassigned_s']) for r in calls))

