"""Plaintext capacity checks. Reuses one fixed public mask per m across message sets."""
from scramble import *
def vectors(n):
    for j in range(8):
        label='holdout-%02d'%j
        seed=int.from_bytes(hashlib.sha256(label.encode()).digest(),'big')
        r=random.Random(seed)
        yield label,np.asarray([complex(r.uniform(-.3,.3),r.uniform(-.3,.3)) for _ in range(n)])
    yield 'constant-real', np.full(n,.30+0j)
    yield 'constant-complex',np.full(n,.30+.30j)
    yield 'alternate',np.where(np.arange(n)%2,.30-.30j,-.30+.30j)
    yield 'zero',np.zeros(n,dtype=complex)
def check(m):
    idx=list(combinations(range(m),3));n=len(idx)
    A=SimpleNamespace(m=m,n=n,subsets=idx,index={x:i for i,x in enumerate(idx)})
    e=CapacityEmbedding(A);w=norms(e);h=e.heads
    gamma=phase_multiplier(e,'balanced')*np.sqrt(np.maximum(1,w/3500))
    result=[]
    def bits(x):
        return float(-np.log2(x)) if x>0 else None
    for label,values in vectors(len(h)):
        z=np.zeros(n,complex);z[h]=values;z[e.conjugate[h]]=values.conj()
        for stage,msg in [(1,z),(2,z*z+.05)]:
            x=e.plan.apply(msg*gamma**2*e.delta,e.Vi)
            assert abs(x.imag).max()<1e-10
            mono=np.asarray(e.change.to_monomial(x),complex)
            row=dict(label=label,stage=stage,peak=float(abs(mono).max()),schur=float(abs(x).max()),records=[])
            for t in (1,2):
                err=e.plan.apply(np.sin(2*np.pi*x.real/t)*t/(2*np.pi)-x.real,e.V)/e.delta/gamma**2
                row['records'].append(dict(t=t,in_range=bool(max(row['peak'],row['schur'])<t/8),max_bits=bits(abs(err[h]).max()),rms_bits=bits(np.mean(abs(err[h])**2)**.5)))
            result.append(row)
    Path('stress-%d.json'%m).write_text(json.dumps(dict(m=m,slots=len(h),job=os.environ.get('SLURM_JOB_ID'),rows=result),allow_nan=False)+'\n')
if __name__=='__main__':check(int(sys.argv[1]))
