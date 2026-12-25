"""Read only completed process outputs. Intervals form a disjoint accounting ledger.
Retain nested events for verification, never add these a second time."""
from fiveenv import *
import shutil
def save(src,name):
    x=read(src);write(R/(name+'.json'),x);return x
def io(t):return any(t.get(k,0) for k in fields[2:])
ledger=[];flags=[]
def put(group,op,t,cycle=0):
    x={k:t.get(k) for k in fields}
    if x['wall_s']==None:x['wall_s']=t['elapsed_s']
    w=x['wall_s'];cpu=x['cpu_s']
    assert math.isfinite(w) and w>=0 and (cpu is None or math.isfinite(cpu))
    purpose=group
    if group in ('prep','key') and (io(t) or 'context_including_code_load' in op):
        group='mixed_'+group
    x.update(purpose=purpose,group=group,op=op,cycle=cycle,cpu_pct=100*cpu/(48*w) if w and cpu!=None else None)
    if group in ('core','recurring') and io(t):flags.append('io:'+op)
    if group=='mixed_key':flags.append('check_key_io:'+op)
    ledger.append(x)
def reconcile(a,b,name):
    if abs(a-b)>max(.01,.001*a):flags.append('residual:'+name)
def nested(cycle,label,t):put('nested',label,t,cycle)
def check_steps(j,steps,total):
    assert any(x['Stage']=='mod_up' for x in steps)
    for v in steps:nested(j,v['Stage'],v)
    reconcile(total,sum(v['wall_s'] for v in steps),'CKKS stages')
v=read(R/'vector.json')
assert digest(vector())==v['hash'] and v['count']==nslots
for k,t in v['costs'].items():put('input' if k=='messages' else 'io',k,t)
keys=read(R/'keys.json') if profile.startswith('rs') else save(W/'keys.json','keys')
if profile.startswith('rs'):
    for k,t in keys['costs'].items():
        group='prep' if k=='parameter_init' else 'key' if k in ('key_noise','secret','public','targets','evaluation') else 'io'
        put(group,k,t)
    plan=read(R/'plan.json');assert plan['vector']==v['hash']
    for k,t in plan['costs'].items():
        group='input' if k in ('encryption_noise','encode','encrypt') else 'io' if k.startswith(('read','write')) else 'check' if 'check' in k else 'prep'
        put(group,k,t)
    if profile=='rs64':
        out=W/'runs'/f'test-{i}'; data=save(out/'00-tensor3/summary.json','measured')
        assert not data['store_first'] and data.get('cycles',2)==2
        assert len(data['hashes'])==20
        offline=save(out/'offline.json','offline')
        assert offline['composed']['depth']==16 and offline['return_composed']['depth']==4
        assert offline['return_composed']['last']['depth']==3
        assert abs(keys['logQ']+keys['logP']-1101)<.001 and keys['rows']==16
        a=save(W/f'result-{i}.json','accuracy')
        assert a['slots']==nslots and a['plan']['vector']==v['hash']
        ac=a['accuracy'];initial=ac['input']['worst'];final=ac['final']['worst'];rms=ac['final']['rms']
        overall=data['outer_in_memory'];peak=overall['peak_process_rss_kib']*1024
        seq=[x['measure'] for x in data['stages'] if x['stage'] in ('bootstrap','square-add')]
        for k in ['write_io','post_conversion','digest_time']:put('post',k,data[k])
    if profile=='rs74':
        out=W/'m74-pilot/next/evenfull/measured';data=save(out/'summary.json','measured')
        offline=save(out/'offline.json','offline');ac=save(out/'accuracy.json','accuracy')
        assert data['slots']==ac['slots']==nslots and data['threads']==48 and data['cross']
        initial=ac['entry_vs_ideal']['minimum_bits'];end=ac['cycles'][-1]['output_vs_ideal']
        final=end['minimum_bits'];rms=end['rms_bits']
        if not ac['passed_both']:flags.append('guard_or_precision')
        overall=data['total'];peak=data['peak_rss_kib']*1024
        seq=[data['individual'][0],data['link'],data['individual'][1]]
    if profile in ('rs64','rs74'):
        for k,t in offline.items():
            if isinstance(t,dict) and ('wall_s' in t or k in ('forward','backward')):
                group='io' if k in ('input_read','public_weights_read','code_read','key_read','key_touch_input_read_and_pack') else 'prep'
                put(group,k,t)
        assert len(seq)==3
        for j,x in enumerate(seq):nested([1,1,2][j],['bootstrap','square-add','bootstrap'][j],x)
        reconcile(overall['wall_s'],sum(x['wall_s'] for x in seq),'chain')
        put('core','chain',overall)
        for j in [1,2]:
            stages=[x for x in data['stages'] if x['cycle']==j and x.get('stage',x.get('name')) not in ('bootstrap','square-add')]
            assert len(stages)==7
            for x in stages:
                op=x.get('stage',x.get('name'));t=x['measure']
                if op=='F1':
                    detail=x['detail'];lift=detail['mod_up_s'];assert lift>=0
                    nested(j,'mod_up',dict(wall_s=lift))
                    if profile=='rs74':
                        entry=detail.get('ordinary_to_weighted_s',0)
                        nested(j,'entry',dict(wall_s=entry))
                        nested(j,'F1_excluding_entry_and_lift',dict(wall_s=t['wall_s']-entry-lift))
                nested(j,op,t)
            rest=seq[2*(j-1)]['wall_s']-sum(x['measure']['wall_s'] for x in stages)
            if profile=='rs64':rest-=stages[0]['detail']['mod_up_s']
            nested(j,'entry_and_timer_residual' if small else 'timer_residual',dict(wall_s=max(0,rest)))
            if rest<-.001 or rest>1:flags.append('stage_gap')
    else:
        data=save(W/'m74-pilot/measured.json','measured')
        ac=save(W/'m74-pilot/accuracy.json','accuracy')
        assert ac['vector']==v['hash'] and data['active']==nslots and data['level']==10
        initial=ac['input']['MinBits'];final=ac['final']['MinBits'];rms=ac['final']['RMSBits']
        peak=data['peak_kib']*1024
        for t in data['timings']:
            if t['stage']=='Setup':
                group='io' if t['part'] in ('input_read_pack','read_and_check','read_relin','load_masks','protect_code') else 'prep'
            else:
                group='recurring' if t['kind']=='offline' else 'core'
                if group=='recurring':assert t['part'] in ('project_keys','compose_weights')
            put(group,t['stage']+'.'+t['part'],t,0 if t['stage']=='Setup' else 1)
        assert sum(t['part']=='project_keys' for t in data['timings'])==10
        nested(1,'span_including_instrumentation',data['call_span'])
else:
    data=save(W/'measured.json','measured')
    assert data['public_hash']==keys['public_hash'] and data['active_slots']==nslots
    assert data['gomaxprocs']==48 and data.get('vector',data.get('input_hash'))==v['hash']
    assert all(not x['Stage'].endswith('_read') for x in keys['setup'])
    assert all('_generate' not in x['Stage'] for x in data['setup'])
    for typ,part in [('creation',keys),('reload',data)]:
        for x in part['setup']:
            k=x['Stage']
            group='key' if '_generate' in k else 'nested' if k.endswith(('_save','_read')) else 'input' if k in ('encrypt','encode','encoder_build','encryptor_build') else 'prep'
            put(group,typ+'.'+k,x)
        for x in part['storage']:put('io',typ+'.'+x['Stage'],x)
    if profile=='ck10':
        assert data['configuration']['OutputLevel']==10
        put('core','bootstrap',data['elapsed'],1)
        check_steps(1,data['steps'],data['elapsed']['wall_s'])
        initial=data['input']['MinBits'];end=data['accuracy'];peak=data['peak_rss']
    else:
        tr=data['trial'];assert tr['Staged']
        for j,k in [(1,'Bootstrap1'),(1,'SquareAdd'),(2,'Bootstrap2')]:put('core',k,tr[k],j)
        for j in [1,2]:check_steps(j,tr[f'Steps{j}'],tr[f'Bootstrap{j}']['wall_s'])
        a={x['Label']:x for x in data['accuracy']}
        initial=a['input']['MinBits'];end=a['bootstrap_2_total'];peak=data['peak_rss_bytes']
    final=end['MinBits'];rms=end['RMSBits']
    write(R/'accuracy.json',data['accuracy'])
if final<10:flags.append('below_10_bits')
assert all(math.isfinite(x) for x in [initial,final,rms])
def total(*groups,field='wall_s'):return sum(x[field] for x in ledger if x['group'] in groups)
online=total('core','recurring');cpu=total('core','recurring',field='cpu_s')
assert online>0 and total('key','mixed_key')>0 and total('prep','mixed_prep')>0 and cpu>0
result=dict(profile=profile,sigma=3.2,seed=i,slots=nslots,vector=v['hash'],public_hash=keys['public_hash'],
    input_bits=initial,final_bits=final,rms_bits=rms,peak_evaluator_gib=peak/2**30,
    key_intervals_s=total('key','mixed_key'),key_clean_s=total('key'),key_mixed_s=total('mixed_key'),
    setup_intervals_s=total('prep','mixed_prep'),setup_clean_s=total('prep'),setup_mixed_s=total('mixed_prep'),recurring_s=total('recurring'),core_s=total('core'),
    measured_online_intervals_s=online,online_cpu_s=cpu,online_vm_pct=100*cpu/(48*online),
    input_s=total('input'),io_and_serialization_s=total('io'),online_io_flag=int(any(x.startswith('io:') for x in flags)),
    flags='|'.join(sorted(set(flags))))
series=os.environ['SERIES']
result['profile']=series
result['slots']=a['coverage']['active']
result.update(a['coverage'])
if not a['coverage']['valid_range']:result['flags']+='|range'
if ac['first']['worst']<0:result['flags']+='|negative_first'
if profile.startswith('rs'):
    pair=read(R/'pairing.json')
    assert pair['h']==128 and pair['vector']==v['hash']
    target={'rs64':1101,'rs74':1699,'rs10':1722}[profile]
    assert round(keys['logQ']+keys['logP'])==target
    if profile=='rs74':
        assert pair['J']==(850 if series=='j850' else 800)
        assert data['implementation']['RS_GRAPH']==('sh30' if series=='j850' else 'shrink7')
else:
    cfg=data['configuration']
    assert (cfg['MainWeight'],cfg['EphemeralWeight'])==(128,0)
    assert cfg==read(S.parent/'parameters'/(profile+'.json'))
    assert round(cfg['LogQP'])==dict(std15=860,fit16=1166,wide16=1699,ck10=1705)[profile]
    if profile=='std15':assert data['levels']==[0,1,0,1]
if final<0:result['flags']+='|negative_precision'
write(R/'intervals.json',ledger);write(R/'metrics.json',result)
print('verified',result,flush=True)
