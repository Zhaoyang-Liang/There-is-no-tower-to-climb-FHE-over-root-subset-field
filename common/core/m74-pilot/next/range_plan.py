"""Select a payload by public coefficient bounds, before encryption."""
from stress import *
from public_root_precision import extended_roots,inverse_root_vandermonde
def data(e):
    m=e.A.m;rr=extended_roots(m);Vi=inverse_root_vandermonde(rr)
    h=e.heads;T=np.asarray(e.A.subsets)[h];z=rr[T]
    delta=(z[:,1]-z[:,0])*(z[:,2]-z[:,0])*(z[:,2]-z[:,1])
    deriv=m*z**(m-1)-1
    coeff=-delta**2/np.prod(deriv,axis=1)
    powers=rr[:,None]**np.arange(m-1,1,-1)
    powers[:,0]-=1
    L=np.zeros((len(h),m-2),np.clongdouble)
    for r in range(3):
        div=(z[:,r]-z[:,(r+1)%3])*(z[:,r]-z[:,(r+2)%3])
        L+=powers[T[:,r]]/div[:,None]
    gram=np.asarray(Vi@Vi.conj().T,complex)
    ids=np.array(e.A.subsets)
    cb=np.sqrt(np.linalg.det(gram[ids[:,:,None],ids[:,None,:]]).real.max())
    return np.asarray(2*abs(coeff[:,None])*abs(L)**3,float),np.asarray((2*cb*cb)*abs(delta)**2,float),L,coeff
def parameters(e,B,floor):
    return phase_multiplier(e,'balanced')**2*np.maximum(floor,norms(e)/B)
def scan(m):
    idx=list(combinations(range(m),3));n=len(idx)
    A=SimpleNamespace(m=m,n=n,subsets=idx,index={x:i for i,x in enumerate(idx)})
    e=CapacityEmbedding(A);h=e.heads
    W,V,_,_=data(e)
    rows=[]
    for B,floor in [(6800,1),(7500,.20),(6250,.20),(5400,.20),(4800,.20),(4400,.15),(4000,.12)]:
        gain=abs(parameters(e,B,floor)[h])
        mono=W*gain[:,None];sch=V*gain**2
        seq=[('norm',norms(e)[h]),('mean',mono.mean(1)),('joint',mono.mean(1)+sch*4),('peak',mono.max(1))]
        for name,cost in seq:
            i=np.argsort(cost,kind='stable')
            r1=np.maximum.accumulate(np.cumsum(mono[i],axis=0).max(axis=1))
            r2=np.sqrt(np.cumsum(sch[i]))
            good=np.flatnonzero(.3*np.sqrt(2)*np.maximum(r1,r2)<=.116)
            k=int(good[-1]+1) if len(good) else 0
            rows.append(dict(B=B,floor=floor,order=name,count=k,mono=float(r1[k-1]),
               schur=float(r2[k-1]),full_mono=float(r1[-1]),full_schur=float(r2[-1])))
    report=dict(m=m,N=n,job=os.getenv('SLURM_JOB_ID'),rows=rows)
    print('maximum',max(rows,key=lambda z:z['count']),flush=True)
    Path('range-plan-%d.json'%m).write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':scan(int(sys.argv[1]))
