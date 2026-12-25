"""Public tests of the layout for two refreshes. No secret material, no security calculations."""
from public_gain import *
def phase_multiplier(e,name):
    f=np.ones(e.A.n,complex)
    if name=='balanced':
        signs=np.random.default_rng(20261222).integers(0,2,len(e.heads))
        f[e.heads]=np.where(signs==0,1.,1j)
        f[e.conjugate[e.heads]]=f[e.heads].conjugate()
    elif name!='positive':raise ValueError(name)
    return f
def estimate(m):
    idx=list(combinations(range(m),3));n=len(idx)
    A=SimpleNamespace(m=m,n=n,subsets=idx,index={x:i for i,x in enumerate(idx)})
    e=CapacityEmbedding(A);w=norms(e);h=e.heads
    slots=np.zeros(n,complex);slots[h]=gen(len(h));slots[e.conjugate[h]]=slots[h].conj()
    result=[]
    for mode in ['positive','balanced']:
        for target in [1800,2400,3500,5500]:
            gamma=phase_multiplier(e,mode)*np.sqrt(np.maximum(1,w/target))
            for stage,msg in [(1,slots),(2,slots*slots+.05)]:
                x=e.plan.apply(msg*gamma**2*e.delta,e.Vi)
                assert abs(x.imag).max()<1.e-10
                mono=np.asarray(e.change.to_monomial(x),complex)
                out=dict(mode=mode,target=target,stage=stage,peak=float(abs(mono).max()),schur=float(abs(x).max()),max_gain=float(max(abs(gamma**2))),records=[])
                for t in (1,2,3,4):
                    if max(out['peak'],out['schur'])/t>=.125:continue
                    err=e.plan.apply(np.sin(2*np.pi*x.real/t)*t/(2*np.pi)-x.real,e.V)/e.delta/gamma**2
                    out['records'].append(dict(t=t,max_bits=-math.log2(float(abs(err[h]).max())),rms_bits=-math.log2(float(np.mean(abs(err[h])**2)))/2))
                result.append(out)
    Path('scramble-%d.json'%m).write_text(json.dumps(dict(rows=result,m=m,job=os.environ.get('SLURM_JOB_ID')),indent=1))
if __name__=='__main__':estimate(int(sys.argv[1]))
