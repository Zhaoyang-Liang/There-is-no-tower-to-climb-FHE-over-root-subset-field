"""All references use complex absolute error in the original message units."""
import numpy as np
import hashlib, json, math, os
from pathlib import Path
HERE=Path(__file__).resolve().parent
PRIVATE=HERE/'private'
RESULT=HERE/'results'
PILOT=HERE.parent/'m74-pilot/next/compare48v1/data'
COUNT=32412
CASES={1:'evenfull/planes-24',2:'evenhold/return-held'}
LIMIT=1e-3
def digest(data):
    return hashlib.sha256(data).hexdigest()
def read(path):
    return json.loads(path.read_text())
def dump(path,out):
    text=json.dumps(out,allow_nan=False,indent=2)+'\n'
    with path.open('x') as f:f.write(text)
def store_private(path,buf):
    if path.exists():
        assert path.is_file() and not path.is_symlink() and path.read_bytes()==buf
        return
    with path.open('xb') as f:f.write(buf)
def checkdir():
    if not __debug__: raise RuntimeError('Checks required')
    os.umask(0o077)
    for path in (HERE,PRIVATE,RESULT):
        assert path.is_dir() and not path.is_symlink() and not path.stat().st_mode&0o077
def stats(x):
    a=np.abs(np.asarray(x,dtype=np.clongdouble))
    assert a.shape==(COUNT,) and np.all(np.isfinite(a))
    d=float(a.max());r=float(np.sqrt(np.mean(a*a)))
    assert d>0 and r>0
    return dict(Max=d,RMS=r,MinBits=-math.log2(d),RMSBits=-math.log2(r),
                quantiles={str(t):float(np.percentile(a,t)) for t in [50,95,99,99.9]},
                pass10=int((a<=2**-10).sum()),pass12=int((a<=2**-12).sum()))
def F(x):
    return x*x+np.longdouble('0.05')
def chain(z,x,a,b,y,reference):
    return {k:stats(v) for k,v in {
      'input':x-z,'bootstrap_1_local':a-x,'bootstrap_1_total':a-z,
      'square_add_local':b-F(a),'square_add_total':b-F(z),
      'bootstrap_2_local':y-b,'bootstrap_2_total':y-F(z),
      'square_add_own':b-F(x),'chain_own':y-F(x),
      'bootstrap_1_common':a-reference,'square_add_common':b-F(reference),'chain_common':y-F(reference)
    }.items()}
def crosscheck(now,then):
    diffs=[abs(now[k]-then[t]) for k,t in [('MinBits','minimum_bits'),('RMSBits','rms_bits')]]
    assert max(diffs)<1e-6,diffs
    return max(diffs)
