"""Equal-magnitude per-slot phases and tracked weights under a square. No keys."""
from scramble import *
def weights(e,w,cap):
    t=np.maximum(1,w/cap) if cap>0 else np.ones_like(w)
    return t*phase_multiplier(e,'balanced')
def assess(m):
    pairs=list(combinations(range(m),3));N=len(pairs)
    A=SimpleNamespace(m=m,n=N,subsets=pairs,index={x:i for i,x in enumerate(pairs)})
    e=CapacityEmbedding(A);w=norms(e)
    vals=gen(N//2)
    cases=[(k,0)for k in (30000,30800,31200,31500,32000)if k<=N//2]
    cases.extend((N//2,c)for c in (0,8000,12000,16000,20000,26000,35000))
    rows=[]
    for count,cap in cases:
        h,z,_=layout(e,w,count,'flat',1,vals)
        g=weights(e,w,cap)
        msg=z*z;msg[h]+=.05;msg[e.conjugate[h]]+=.05
        item=dict(count=count,cap=cap,w=float(w[h].max()),cycles=[])
        for d,s in [(1,z),(2,msg)]:
            t=g**d;data=e.plan.apply(s*t*e.delta,e.Vi)
            assert abs(data.imag).max()<1e-9
            x=data.real;mono=np.asarray(e.change.to_monomial(x),float)
            y=e.plan.apply(np.sin(2*np.pi*x)/(2*np.pi)-x,e.V)/e.delta/t
            p=dict(gain=float(abs(t[h]).max()),norm=float((w[h]/abs(t[h])).max()),
                peak=float(abs(mono).max()),schur=float(abs(x).max()),sine_bits=float(-np.log2(abs(y[h]).max())))
            item['cycles'].append(p)
        rows.append(item)
    Path('rotate-%d.json'%m).write_text(json.dumps(dict(m=m,rows=rows,job=os.environ.get('SLURM_JOB_ID')))+'\n')
if __name__=='__main__':assess(int(sys.argv[1]))
