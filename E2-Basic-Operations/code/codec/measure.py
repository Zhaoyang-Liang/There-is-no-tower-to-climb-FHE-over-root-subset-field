from codec import Codec
import os,sys,json,math,time,hashlib,platform,resource
import numpy as np
import fiveenv as f
from pathlib import Path
from integer_basis import TensorBasisChange, IntegerBasisChange
if not __debug__:raise RuntimeError('checks required')
seed=int(os.environ['SEED']); assert 1<=seed<=10
assert len(os.sched_getaffinity(0))==48
base=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_text())
raw=f.vector()
x=np.frombuffer(raw,'<c16')
assert x.size==32412 and f.digest(raw)==read(base/'expected.json')[str(seed)]['vector']
assert len(set(x))==len(x)
scale=34359738421
q=2**46+15
E=Codec()
assert E.n==64824 and len(E.heads)==32412
rows=[]
# No key material is used. Each level is a fresh invocation on the same message vector.
for level in [10,5,1]:
    modulus=q*scale**level
    t=f.stamp()
    mx=E.encode(x,np.longdouble(scale))
    enc=f.diff(t,f.stamp())
    t=f.stamp()
    y=E.decode(mx,scale)
    dec=f.diff(t,f.stamp())
    assert all(z['wall_s']>0 and z['cpu_s']>0 for z in (enc,dec))
    assert len(y)==len(x) and 2*int(np.max(abs(mx)))<modulus
    err=float(np.max(abs(x-y)))
    assert 0<err<0.01 and np.isfinite(err)
    digest=f.digest(np.asarray(mx,dtype='<i8').tobytes())
    rows.append(dict(level=level,logq=math.log2(modulus),times=dict(Encode=enc,Decode=dec),
                     max_error=err,bits=-math.log2(err),coeff_hash=digest))
    del y
assert len({r['coeff_hash'] for r in rows})==1
# Untimed independent basis checks. Do not execute any other benchmark operation.
s0=TensorBasisChange(74).to_schur(mx)
assert np.array_equal(E.to_schur(mx),s0)
# Check each rounded coefficient against the previous integral degree-block map.
ref=IntegerBasisChange(74)
old=np.asarray(ref.to_monomial(E.check_s),complex)
assert np.max(abs(old.imag))<1e-8
oldscaled=old.real.astype(np.longdouble)*scale
expected=np.rint(oldscaled).astype(np.int64)
gap=np.abs(expected-mx.astype(np.int64))
assert int(gap.max())<=1
checks=dict(schur_exact=True,rounding_differences=int(np.count_nonzero(gap)),max_delta=int(gap.max()),
            max_rounding_distance=float(np.max(abs(oldscaled-mx.astype(np.int64)))))
out=dict(profile='rs10',series='codec',seed=seed,N=E.n,slots=x.size,scale=scale,vector=f.digest(raw),
    python=platform.python_version(),numpy=np.__version__,cores=len(os.sched_getaffinity(0)),rows=rows,checks=checks,
    utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()))
p=base/'data'/('rs10-%d.json'%seed)
assert not p.exists()
f.write(p,out)
print(seed,checks,[round(r['bits'],4) for r in rows],flush=True)
