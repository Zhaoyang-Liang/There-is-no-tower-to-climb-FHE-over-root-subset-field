"""Private post-run stage decomposition for the unpermuted Newton and original
layouts. No message, key, carry vector or intermediate coordinate leaves here.
"""
import sys,json,math
from pathlib import Path
import runtime
runtime.build()
import numpy as np
from kernels import native_env
native_env()
from monomial_ring import MonomialRing
from crt_ntt_ring import CRTNTTRing
from extended_diagnostic_embedding import ExtendedCapacityEmbedding
from run_distributed_bootstrap import load_pickle,Cipher
from diagnostic_bootstrap import phase

def stats(v):
    x=abs(v)
    maximum=float(x.max());rms=float(np.sqrt(np.mean(x*x)))
    if not math.isfinite(maximum):raise ValueError('nonfinite')
    return dict(max=maximum,rms=rms,minimum_bits=-math.log2(maximum) if maximum else None,
                rms_bits=-math.log2(rms) if rms else None)

def measure(root,run):
    cfg=json.load(open(root/'manifest.json'))
    if cfg.get('layout')=='disjoint-v1':raise ValueError('permuted layout unsupported')
    q=int(cfg['q']);J=cfg['J'];t=cfg['t0'];D=int(cfg['linear_weight_scales']['forward'][2])
    M=int(cfg['Q']);A=MonomialRing(CRTNTTRing(cfg['m']))
    E=ExtendedCapacityEmbedding(A);N=E.A.n;heads=np.asarray(cfg['message_heads']);bar=E.conjugate
    s=np.array(json.load(open(root/'private/secret.json')),dtype=object)
    ql=np.longdouble(q);tau=2*np.longdouble('3.1415926535897932384626433832795028841971693993751')
    tag=run/'summary.json'
    rotated=tag.exists() and json.loads(tag.read_text()).get('evalmod')=='complex'
    orientation=np.where(np.arange(N)<bar,1j,-1j)
    def load(name):return load_pickle(run/(name+'.pkl'))['cipher']
    def decode(c,scale):return E.decode(phase(A,c,s),scale)
    def unpack(v,scale):
        a=decode(v[0],scale);b=decode(v[1],scale)
        y=np.where(np.arange(N)<bar,a,b)
        return -orientation*y if rotated else y
    def scatter(v):
        # The backward map takes the real Schur component. Reconstructing
        # complex coefficients here would misattribute the dropped imaginary
        # part to B3 (especially large for rejected forward variants).
        return (E.plan.apply(v.real,E.V)/E.delta)[heads]
    def discarded(v):
        return t*(E.plan.apply(v.imag,E.V)/E.delta)[heads]
    def schur(x):
        return np.array([np.longdouble(str(v)) for v in A.to_schur(x)])/ql
    rows=[]
    for cycle in (1,2):
        prefix='cycle%d-'%cycle
        if not (run/(prefix+'F3.pkl')).exists():break
        cin=load('input' if cycle==1 else 'square-add')
        y=phase(A,cin,s)
        h=phase(A,Cipher(cin.c0,cin.c1,M),s)
        x=schur(y);w=schur(h);scaled=w/(J+2)
        anchor=E.decode(y,ql)[heads]
        guard=int(cfg.get('flat',{}).get('guard',0))
        phase_scale=(np.longdouble(1<<50) if cfg.get('flat',{}).get('transfer') else np.sqrt(ql*np.longdouble(D)))*(1<<guard)
        if cfg.get('phase_rns'):phase_scale=np.longdouble(cfg['phase_rns']['scales'][0])
        estimate=unpack(load(prefix+'F3'),phase_scale)
        ideal_sine=np.sin(tau*x)/tau
        rho=np.sin(tau*(J+2)*estimate)/tau
        record=dict(cycle=cycle,mono_peak_fraction=float(max(abs(y))/q),schur_peak_fraction=float(max(abs(x))),
                    carry_max=float(max(abs(w-x))),F3_on_normalized_input=stats(estimate-scaled),
                    integral_check=float(np.max(abs((w-x)-np.rint(w-x)))),
                    imag_max=float(abs(estimate.imag).max()),ladder={})
        assert record['integral_check']<1e-9
        record['input_contract']=bool(record['mono_peak_fraction']<.125 and record['schur_peak_fraction']<.125 and record['carry_max']<=J+1.e-9)
        record['projection']='real Schur component'
        record['complex_phase']=rotated
        record['discarded_ideal_phase']=stats(discarded(rho))
        values=[anchor,scatter(ideal_sine),scatter(rho)]
        names=['sine_approximation','forward_phase']
        if (run/(prefix+'EvalMod.pkl')).exists():
            m_bits=int(cfg.get('coefficient_return',{}).get('margin_bits',24))
            act=unpack(load(prefix+'EvalMod'),q<<m_bits)/tau
            record['discarded_evalmod']=stats(discarded(act))
            record['EvalMod_local_normalized']=stats((act-rho)*tau)
            if rotated:
                target=-orientation*np.expm1(orientation*tau*(J+2)*estimate)/tau
                record['EvalMod_exp_circuit']=stats((act-target)*tau)
                record['exp_real_projection_shift']=stats(t*scatter(target-rho))
            names+=['evalmod_circuit'];values.append(scatter(act))
        if (run/(prefix+'B3.pkl')).exists():
            names+=['backward'];values.append(decode(load(prefix+'B3')[0],ql)[heads])
        errors=[]
        for i,name in enumerate(names):
            step=t*(values[i+1]-values[i]);errors.append(step)
            record['ladder'][name]=stats(step)
        actual=t*(values[-1]-anchor)
        record['sum_check']=float(abs(sum(errors)-actual).max())
        record['cumulative_local']=stats(actual);rows.append(record)
        print('cycle',cycle,'contract',record['input_contract'],'stage_rms_bits',
              {k:round(v['rms_bits'],3) for k,v in record['ladder'].items()},'total',round(record['cumulative_local']['rms_bits'],3),flush=True)
    assert rows
    dest=run/'decomposition.json'
    if dest.exists() and 'projection' not in json.loads(dest.read_text())[0]:
        old=run/'unprojected-diagnostic.json'
        if not old.exists():dest.rename(old)
    dest.write_text(json.dumps(rows,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':measure(Path(sys.argv[1]),Path(sys.argv[2]))
