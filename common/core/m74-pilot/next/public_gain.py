"""Public plaintext experiments on a single message vector per dimension. No cryptographic key."""
import sys,os,math,json
import random,hashlib
from pathlib import Path
from itertools import combinations
from types import SimpleNamespace
import numpy as np
import runtime
from capacity_embedding import CapacityEmbedding
def gen(n):
    r=random.Random(int.from_bytes(hashlib.sha256(b'102:messages').digest(),'big'))
    return np.array([complex(r.uniform(-.3,.3),r.uniform(-.3,.3)) for _ in range(n)])
def norms(e):
    gram=e.V@e.V.conj().T
    t=np.asarray(e.A.subsets)
    w=np.sqrt(np.linalg.det(gram[t[:,:,None],t[:,None,:]]).real)/abs(e.delta)
    return np.maximum(w,w[e.conjugate])
def gain(e,w,name):
    if name=='flat':return np.ones_like(w)
    g=w/w.min()
    if name.startswith('cap'):return np.minimum(g,float(name[3:]))
    if name=='equal':return g
    if name=='half':return np.sqrt(g)
    if name=='vand':return 1j*abs(e.delta).max()/e.delta
    raise ValueError(name)
def layout(e,w,count,name,t,values):
    h=np.sort(e.heads[np.argsort(w[e.heads],kind='stable')[:count]])
    assert len(h)==count
    z=np.zeros(e.A.n,complex);z[h]=values[:count];z[e.conjugate[h]]=z[h].conj()
    g=gain(e,w,name)
    return h,z,g
def one(e,w,count,name,values):
    h,z,g=layout(e,w,count,name,1,values)
    x=e.plan.apply(z*e.delta*g,e.Vi)
    y=np.asarray(e.change.to_monomial(x),complex)
    assert max(abs(x.imag))<1e-10 and max(abs(y.imag))<1e-9
    vals=dict(count=count,name=name,norm=float(w[h].max()),effective=float(max(w[h]/abs(g[h]))),peak=float(abs(y).max()),schur=float(abs(x).max()),max_g=float(abs(g[h]).max()),samples=[])
    x=x.real
    for t in (1,2,4,8,16):
        if max(vals['peak'],vals['schur'])>=t/8:continue
        err=e.plan.apply(np.sin(2*np.pi*x/t)*t/(2*np.pi)-x,e.V)/e.delta/g
        vals['samples'].append(dict(t=t,worst=-math.log2(abs(err[h]).max()),rms=-math.log2(np.mean(abs(err[h])**2))/2))
    return vals
def main(m):
    pairs=list(combinations(range(m),3));N=len(pairs)
    A=SimpleNamespace(m=m,n=N,subsets=pairs,index={x:i for i,x in enumerate(pairs)})
    e=CapacityEmbedding(A);w=norms(e)
    vals=gen(N//2)
    cases=[(k,'flat') for k in [3052,8192,16384,20000,24000,26000,28000,30000,31000,32000,N//2] if k<=N//2]
    cases+=[(N//2,x) for x in ['cap4','cap16','cap64','cap256','half','equal','vand']]
    cases+=[(k,x) for k in (24000,28000,30000,32000) if k<=N//2 for x in ['cap4','cap16','equal']]
    rows=[one(e,w,k,x,vals) for k,x in cases]
    print(m,len(rows),flush=True)
    Path('gain-%d.json'%m).write_text(json.dumps(dict(m=m,rows=rows,job=os.environ.get('SLURM_JOB_ID')),indent=1)+'\n')
if __name__=='__main__':main(int(sys.argv[1]))
