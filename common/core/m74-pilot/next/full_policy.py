"""Choose all public gains before message generation.
The exponential loss ranks alternatives and provides no probability guarantee."""
from range_plan import *
from scipy.optimize import minimize
from itertools import permutations
def full(e,cap=.118,nu=10.,floor=.65):
    W,V,L,C=data(e);h=e.heads;r=norms(e)[h]
    A=W*r[:,None]
    high=max(A.sum(0))
    B=float(high*.3*np.sqrt(2)/cap)
    A*=len(r)/high
    def primal(cost):
        u=np.ones_like(cost)
        for j in range(12):
            v=1+np.log(2*nu*u/np.maximum(cost,1e-18))/nu
            u=np.sqrt(np.clip(v,floor**2,1.7**2))
        return u
    def driver(y):
        c=A@y;x=primal(c)
        obj=np.exp(nu*(1-x*x))
        return y.sum()-(obj+c*x).mean(),1-A.T@x/len(x)
    y=np.full(A.shape[1],2*nu/A.shape[1])
    z=minimize(driver,y,jac=True,method='L-BFGS-B',bounds=[(0,None)]*len(y),
        options={'maxiter':130,'ftol':5.e-13,'gtol':1e-9,'maxcor':15})
    x=primal(A@z.x);x=x/(A.T@x/len(x)).max()
    t=r*x/B
    m=np.asarray(e.A.subsets)[h]
    I=np.array((0,1,2))
    b=np.linalg.det(e.Vi[I[:,None,None],m[None,:,:]].transpose(1,0,2))*e.delta[h]
    w=phase_multiplier(e,'balanced')[h]**2*t
    ang=np.angle(w*b)
    w*=np.exp(1j*((np.pi/2)*np.rint(ang*2/np.pi)-ang))
    target=np.zeros(e.A.n,complex);target[h]=w;target[e.conjugate[h]]=w.conj()
    assert np.all(target!=0)
    details=dict(cap=cap,nu=nu,B=B,axis=float(.6*(abs(w*b)).sum()),target_max=float(max(t)),
        target_min=float(min(t)),cost=float(np.exp(-nu*x**2).sum()),uniform=float(len(x)*np.exp(-nu)),
        selected=int(len(x)),success=bool(z.success),factors=np.percentile(x,[0,1,10,50,90,99,100]).tolist(),
        weights=(np.array([0,.1,.3,1,2,4,8,16])[:,None]<t[None,:]).sum(axis=1).tolist(),
        quantiles=np.percentile(r/t,[0,50,90,99,100]).tolist())
    return target,details,(W,V,L,C)
class Correction:
    """Weighted right inverse for a conjugation-closed set of sensitive coordinates."""
    def __init__(self,e,h):
        self.e=e;self.j=np.r_[h,e.conjugate[h]]
        self.ijk=t=np.array(e.A.subsets)[self.j]
        self.P=e.V[:,:72]
        G=self.P@self.P.conj().T
        R=sum(G[t[:,0,None],t[:,i]]*G[t[:,1,None],t[:,j]]*G[t[:,2,None],t[:,k]] for i,j,k in permutations(range(3)))/6
        from scipy.linalg import cho_factor
        self.factor=cho_factor(R)
        self.parts=tuple(e.change.partitions.T)
    def apply(self,v):
        from scipy.linalg import cho_solve
        c=cho_solve(self.factor,np.ascontiguousarray(v[self.j]))
        cube=np.zeros((74,74,74),complex)
        for p in permutations(range(3)):cube[tuple(self.ijk[:,p].T)]=c/6
        F=self.P.conj().T
        for a in range(3):
            cube=np.moveaxis(cube,a,0);sh=cube.shape[1:]
            cube=(F@cube.reshape(74,-1)).reshape((72,)+sh)
            cube=np.moveaxis(cube,0,a)
        assert np.max(abs(cube.imag))<1e-7
        return cube.real[self.parts]
def approx(e,x):
    # The direct monomial tensor avoids division by small Vandermonde factors.
    G=e.V[:,:72]
    cube=np.zeros((72,72,72),complex)
    for p in permutations(range(3)):cube[tuple(e.change.partitions[:,p].T)]=x
    for a in range(3):
        cube=np.moveaxis(cube,a,0);sh=cube.shape[1:]
        cube=(G@cube.reshape(72,-1)).reshape((74,)+sh)
        cube=np.moveaxis(cube,0,a)
    return cube[tuple(np.array(e.A.subsets).T)]
def adapt(e,t,scale,active=320,steps=6):
    """Round the exit mask with residual feedback on the largest gains."""
    h=e.heads;w=norms(e)[h]
    v=scale/t
    b=e.plan.apply(v*e.delta,e.Vi)
    c=np.asarray(e.change.to_monomial(b),complex);assert max(abs(c.imag))<1.e-6
    y=c.real.copy();chosen=h[np.argsort(-abs(t[h]),kind='stable')[:active]]
    q=Correction(e,chosen)
    history=[];best=np.inf
    for j in range(steps+1):
        z=np.rint(y).astype(np.int64)
        out=approx(e,z)
        diff=(v-out)
        rel=diff[h]/v[h]
        eff=np.abs(w*out[h]/scale)
        loss=float(max(abs(rel)))
        history.append(dict(iteration=j,peak=loss,effective=float(max(eff)),
            RMS=float(np.mean(abs(rel)**2)**.5),max_high=float(max(abs(diff[chosen]/v[chosen])))))
        if loss<best:best=loss;mask=z.copy()
        if j<steps:
            step=q.apply(diff)
            if not j:
                d=approx(e,step)[chosen]-diff[chosen]
                assert max(abs(d))<2.e-6,max(abs(d))
            y+=step
    return mask.reshape(1,-1),history
def evaluate(e,cap=.118):
    t,a,bank=full(e,cap)
    W,V,L,C=bank;h=e.heads
    print('rule',a,flush=True)
    result=dict(rule=a,sets=[],job=os.getenv('SLURM_JOB_ID'))
    for mlog in (15,17):
        r,hist=adapt(e,t,2**mlog)
        g=2**mlog/approx(e,r[0])
        cost=float(np.max((W.T@np.abs(g[h]))*.3*np.sqrt(2)))
        print('mask',mlog,'peak',cost,'effective',min(u['effective']for u in hist),'errors',[round(u['peak'],4)for u in hist],flush=True)
        result['sets'].append(dict(bits=mlog,first=cost,history=hist))
    return result
if __name__=='__main__':
    m=74;idx=list(combinations(range(m),3));A=SimpleNamespace(m=m,n=len(idx),subsets=idx,index={x:i for i,x in enumerate(idx)})
    result=evaluate(CapacityEmbedding(A))
    Path('full-policy.json').write_text(json.dumps(result,indent=2)+'\n')
