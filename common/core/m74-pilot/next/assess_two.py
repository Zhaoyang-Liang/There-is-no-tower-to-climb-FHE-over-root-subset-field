"""Private verification, separate process after both timers have ended."""
from check import *
from run_distributed_bootstrap import load_pickle,Cipher
import quality
from public_gain import norms
base=Path(os.environ['RS_CASE']);root=base/'input';run=base/os.environ['RS_TRIAL']
cfg=json.loads((root/'manifest.json').read_text());summary=json.loads((run/'summary.json').read_text())
q=int(cfg['q']);Q=int(cfg['Q']);J=cfg['J'];t=cfg['t0'];ql=np.longdouble(q)
tau=np.longdouble('6.28318530717958647692528676655900576839')
A=MonomialRing(Even(cfg['m']));e=CapacityEmbedding(A);E=ExtendedCapacityEmbedding(A);n=A.n
s=np.array(json.load(open(root/'private/secret.json')),object)
ideal=np.load(root/'private/ideal.npy')
h=np.array(cfg['message_heads']);bar=E.conjugate
assert np.all(h<bar[h]) and len(h)==len(set(h))==summary['slots']==cfg['S'] and all(ideal[h]!=0)
orientation=np.where(np.arange(n)<bar,1j,-1j)
w=norms(e);H=h[np.argsort(w[h],kind='stable')]
tracked=cfg['message_layout'].startswith('tracked-')
terminal=cfg.get('terminal_unit',False)
cross=bool(cfg.get('cross'))
if cross:
    from cross import static_inverse
    assert cfg.get('ordinary_entry') and terminal and summary['cross']
    scale=json.loads((root/'maps.json').read_text())['B']['mask_scale']
    g=second_gain=static_inverse(A,np.load(root/'B4last.npy'),scale)
    out_gain=np.ones(n)
    assert all(v['detail']['exit']=='last' for v in summary['stages'] if v['name']=='B3')
elif terminal:
    from terminal import gains
    scale=json.loads((root/'maps.json').read_text())['B']['mask_scale']
    g,out_gain,second_gain=gains(A,np.load(root/'B4.npy'),np.load(root/'B4last.npy'),scale)
    assert summary['terminal_unit'] and summary['stages'][-1]['detail']['exit']=='last'
elif tracked:
    g=out_gain=np.load(root/'private/gain.npy')
elif cfg['message_layout'].startswith('cascade'):
    lam=np.load(root/'private/lambda.npy');g=np.load(root/'private/gain.npy');out_gain=1/lam
    assert max(abs(g*lam*lam-1))<1e-14
else:
    assert cfg['message_layout']=='flat'
    g=out_gain=np.ones(n)
def load(name):
    return load_pickle((root if name=='input' else run)/(name+'.pkl'))['cipher']
def stats(z):
    r=quality.stats(z[h]);r.update(pass10=int(np.sum(abs(z[h])<=2**-10)),pass12=int(np.sum(abs(z[h])<=2**-12)),
        abs_percentiles={str(i):float(np.percentile(abs(z[h]),i)) for i in (50,90,95,99,99.9)})
    return r
def decode(c,scale):return E.decode(phase(A,c,s),scale)
def read(c,scale):
    y,z=[decode(c[i],scale) for i in (0,1)]
    return -orientation*np.where(np.arange(n)<bar,y,z)
def scatter(x):return E.plan.apply(x.real,E.V)/E.delta
def schur(x):return np.asarray(A.to_schur(x),np.longdouble)/ql
def cycle(c,orig):
    pre=f'cycle{c}-'
    in_weight=g**c if tracked else g
    out_weight=out_gain**c if tracked else out_gain
    if terminal and c==2:in_weight=second_gain;out_weight=1
    cin=load(('converted' if cfg.get('ordinary_entry') else 'input') if c==1 else 'square-add')
    assert cin.modulus==q
    y=phase(A,cin,s);x=schur(y);a=schur(phase(A,Cipher(cin.c0,cin.c1,Q),s))
    carry=a-x
    guard=dict(mono=float(max(abs(y))/q),schur=float(abs(x).max()),max_carry=float(max(abs(carry))),
               integrality_error=float(max(abs(carry-np.rint(carry)))))
    guard['pass']=guard['mono']<.125 and guard['schur']<.125 and guard['max_carry']<=J+1e-9 and guard['integrality_error']<1e-9
    anchor=t*scatter(x)/in_weight
    lift=read(load(pre+'F3'),np.longdouble(cfg['phase_rns']['scales'][0]))*(J+2)
    rho=np.sin(tau*lift)/tau
    act=read(load(pre+'EvalMod'),q<<int(cfg['coefficient_return']['margin_bits']))/tau
    cout=load(pre+'B3')[0];assert cout.modulus==q*q
    out=decode(cout,ql/t)
    if not (terminal and (c==2 or cross)):out=out/out_weight
    vs=[anchor,t*scatter(np.sin(tau*x)/tau)/in_weight,t*scatter(rho)/in_weight,t*scatter(act)/in_weight,out]
    names=['sine','forward','evalmod','return']
    record=dict(cycle=c,guard=guard,incoming_vs_ideal=stats(anchor-orig),output_vs_ideal=stats(out-orig),
       output_vs_input=stats(out-anchor),coefficient_phase=quality.stats(lift-a),
       ladder={k:stats(v-u) for k,v,u in zip(names,vs[1:],vs)},prefix=[])
    for count in sorted({1126,3052,20832,28000,29820,30000,32000,len(h)}):
        if count<=len(h):record['prefix'].append(dict(count=count,max_norm=float(w[H[count-1]]),accuracy=quality.stats((out-orig)[H[:count]])))
    print('cycle',c,guard,'precision',[(k,round(v['minimum_bits'],4)) for k,v in record.items() if isinstance(v,dict) and 'minimum_bits'in v],flush=True)
    return record,out,anchor
first,z,first_anchor=cycle(1,ideal)
second,final,linked=cycle(2,ideal*ideal+np.longdouble('.05'))
sq=stats(linked-z*z-np.longdouble('.05'))
cost=summary['total']['wall_s'];pass_all=all(v['guard']['pass'] and v['output_vs_ideal']['pass10']==len(h) for v in [first,second])
out=dict(m=cfg['m'],N=n,slots=len(h),layout=cfg['message_layout'],t0=t,
      max_input_gain=float(abs(g[h]).max()),max_output_gain=float(abs(out_gain[h]).max()),second_input_gain=float(abs(second_gain[h] if terminal else g[h]**2 if tracked else g[h]).max()),
      last_output_gain=1 if terminal else float(abs(out_gain[h]**2 if tracked else out_gain[h]).max()),ordinary_last_output=bool(terminal or cfg['message_layout']=='flat'),
      cycles=[first,second],link_vs_actual_square=sq,total_s=cost,
      us_per_complete_chain_slot=1.e6*cost/len(h),passed_both=pass_all)
if cfg.get('ordinary_entry'):
    original=load('input')
    assert original.modulus==q*q and terminal and t==1 and summary['entry_reference']['exact_coefficients']==2*n
    ordinary_input=decode(original,ql)
    out.update(ordinary_initial=True,entry_vs_ideal=stats(ordinary_input-ideal),conversion_vs_entry=stats(first_anchor-ordinary_input))
if cross:
    partner=load('partner')
    assert partner.modulus==q*q
    shadow=decode(partner,ql)/g
    out.update(both_outputs_ordinary=True,partner_vs_first=stats(shadow-z),partner_vs_ideal=stats(shadow-ideal),
        link_vs_cross=stats(linked-z*shadow-np.longdouble('.05')))
print('chain verification',pass_all,'link min bits',sq['minimum_bits'],flush=True)
(run/'accuracy.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
