import prepare as p
import sys,json,math
from pathlib import Path
import numpy as np
from extended_diagnostic_embedding import ExtendedCapacityEmbedding
from run_distributed_bootstrap import load_pickle
from diagnostic_bootstrap import phase
i=sys.argv[1];d=Path('runs/all64-'+i);r=Path('runs/test-'+i+'/00-tensor3')
cfg=json.loads((d/'manifest.json').read_text());q=int(cfg['q'])
A=p.MonomialRing(p.CRTNTTRing(64,1));E=ExtendedCapacityEmbedding(A)
h=np.asarray(cfg['message_heads']);assert np.array_equal(h,p.CapacityEmbedding(A).heads)
s=np.asarray(json.loads((d/'private/secret.json').read_text()),object)
z=np.load(d/'private/ideal.npy')[h]
from policy64 import norms
from os import environ
old=norms(p.CapacityEmbedding(A))[h]<=384
active=old if environ['SERIES']=='rs_cut' else np.ones_like(old)
assert len(z)==20832 and int(old.sum())==3052
assert len(set(z[active]))==active.sum() and np.all(z[~active]==0)
assert np.array_equal(z[active].astype('<c16'),np.fromfile('input.c128',dtype='<c16')[active])
g=1/E.decode(np.load(d/'B4.npy')[0].astype(object),np.longdouble(cfg['exit_scale']))[h]
ranges={}
def decode(name,M,weighted=False):
    c=load_pickle(r/(name+'.pkl'))['cipher'];assert c.modulus==M
    y=phase(A,c,s)
    if M==q:
        ranges[name]=[float(max(abs(v))/q) for v in (y,A.to_schur(y))]
    return E.decode(y,np.longdouble(q))[h]/(g if weighted else 1)
x=decode('input',q*q)
a=decode('weighted-input',q,True)
b=decode('bootstrap-1',q*q)
u=decode('partner',q*q,True)
v=decode('square-add',q,True)
w=decode('bootstrap-2',q*q)
def metrics(err):
    assert np.isfinite(err).all()
    return dict(worst=-math.log2(float(max(abs(err)))),rms=-.5*math.log2(float(np.mean(abs(err)**2))),pass10=int(np.sum(abs(err)<=2**-10)))
acc={k:metrics(err[active]) for k,err in [('input',x-z),('weighted',a-z),('first',b-z),('partner',u-z),('connector_local',v-(b*u+.05)),('square_add',v-(z*z+.05)),('second_local',w-v),('final',w-(z*z+.05))]}
data=json.loads((r/'summary.json').read_text());t=data['outer_in_memory']
times=[(row['cycle'],row['stage'],row['measure']['wall_s']) for row in data['stages']]
assert len(times)==17
result=dict(round=i,slots=len(z),ranges=ranges,accuracy=acc,online=t,stages=times,plan=json.loads((d/'plan.json').read_text()))
ok1=abs(b-z)<=2**-10
ok2=abs(w-(z*z+.05))<=2**-10
both=active & ok1 & ok2
result['coverage']=dict(active=int(active.sum()),retained=int(sum(both & old)),
                         restored=int(sum(both & ~old)),both=int(both.sum()),
                         first=int(sum(active & ok1)),second=int(sum(active & ok2)),
                         valid_range=bool(max(map(max,ranges.values()))<.125))
print(acc,ranges,t,flush=True)
p.save(Path('result-'+i+'.json'),result)
# Preserve range violations as observed outcomes.
