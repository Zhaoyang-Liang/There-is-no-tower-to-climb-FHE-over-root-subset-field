"""Adapt the 13 native bases only. All boundary moduli, keys and key-switch
divisors are those of the 10-level reference. No secret material is loaded."""
import base74 as b
from base74 import *
from sympy import isprime
import hashlib
b.run=run=Path('next/fast10')
oldM=tuple(M)
extra=[2251799813685001,2251799813684851,2251799813684401,2251799813683951,4503599627366701,576460760307355051]
J=math.prod(extra)
assert 0<H-J and (H-J)*10**16<H
def omega(p):
    assert p%150==1 and isprime(p) and p<1<<60
    for g in range(2,1000):
        w=pow(g,(p-1)//150,p)
        if all(pow(w,150//k,p)!=1 for k in (2,3,5)):
            assert pow(w,150,p)==1
            return w
    raise ValueError(p)
plan=dict(plan)
plan['bases']=[extra+list(ps) for ps in plan['bases']]
plan['primes']=extra+list(plan['primes'])
plan['roots']=list(map(omega,extra))+list(plan['roots'])
assert len(set(plan['primes']))==len(plan['primes'])
M[:-1]=list(map(math.prod,plan['bases']))
assert M==[m*J for m in M0[:-1]]+[q**3*D**2*H]
assert op.M is M and op.L[-1]>M[-1] and all(Q%k==0 for k in op.L)
assert all(sum(ps)<(1<<62)-128 for ps in plan['bases'])
plan['moduli']=M
with mp.workdps(390):
    scales=[None]*len(M)
    scales[-1]=int(op.S[-1])
    for i in range(len(M)-2,-1,-1):
        scales[i]=mp.sqrt(mp.mpf(scales[i+1])*M[i]/M[i+1])
    mismatch=float(abs(scales[0]/op.S[0]*H/J-1))
    assert mismatch<1e-16
    plan['scales']=[str(x) for x in scales]
    op.S=scales
    op.adjust=phase_rns.moves(plan)
cfg['phase_rns']=b.plan=plan
op.native_map=dict(zip(M[:-1],plan['bases']))
b.native_roots=native_roots=dict(zip(plan['primes'],plan['roots']))
op.factor_plan=factor_program.build(M,op.S[-1],graph.OPS,graph.DEN)
assert len(op.native_map)==13 and max(map(len,op.native_map.values()))==21
orig_spectrum=b.F
probe=c.CDLL(os.environ['RS_FLOW_LIB'])
F=probe.spectrum_size()
assert F==585200 and orig_spectrum==551300
from boot10 import run_front,run_back,restore,save,relin,records,watch,stamp,diff,out
assert out==run/'private' and not (run/'input').exists()
def details():
    return dict(extra=extra,ratio_error=(J-H)/H,scale_error=mismatch,
                logQ=math.log2(Q),logP=math.log2(P),q=q,r=r,logOut=math.log2(q*r**10),
                logM=list(map(math.log2,M)),logK=list(map(math.log2,op.L)),scale=[float(mp.log(x,2)) for x in scales],
                native_width=list(map(len,plan['bases'])),digits=[op.switch_plan(k)[0] for k in op.L])
if __name__=='__main__':
    import boot10
    ev.sq=boot10.Key()
    print(details(),flush=True)
    if sys.argv[1:]==['front']:
        assert not (out/'front.json').exists()
        (run/'results/plan.json').write_text(json.dumps(details(),indent=2))
        y=run_front()
        assert np.array_equal(restore('front')['y'],y)
        print('front ready',y.shape,flush=True)
