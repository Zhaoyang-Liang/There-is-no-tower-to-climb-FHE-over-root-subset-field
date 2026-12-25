import numpy as np
from public_root_precision import extended_roots,inverse_root_vandermonde
from itertools import permutations
from scipy.optimize import minimize
def norms(e):
    gram=e.V@e.V.conj().T
    t=np.asarray(e.A.subsets)
    w=np.sqrt(np.linalg.det(gram[t[:,:,None],t[:,None,:]]).real)/abs(e.delta)
    return np.maximum(w,w[e.conjugate])
def phase_multiplier(e,name):
    f=np.ones(e.A.n,complex)
    if name=='balanced':
        signs=np.random.default_rng(20261222).integers(0,2,len(e.heads))
        f[e.heads]=np.where(signs==0,1.,1j)
        f[e.conjugate[e.heads]]=f[e.heads].conjugate()
    elif name!='positive':raise ValueError(name)
    return f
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
def approx(e,x):
    # The direct monomial tensor avoids division by small Vandermonde factors.
    G=e.V[:,:62]
    cube=np.zeros((62,62,62),complex)
    for p in permutations(range(3)):cube[tuple(e.change.partitions[:,p].T)]=x
    for a in range(3):
        cube=np.moveaxis(cube,a,0);sh=cube.shape[1:]
        cube=(G@cube.reshape(62,-1)).reshape((64,)+sh)
        cube=np.moveaxis(cube,0,a)
    return cube[tuple(np.array(e.A.subsets).T)]
def table(e,h,cols):
    p=e.change.partitions[cols]
    s=np.asarray(e.A.subsets)[h]
    P=e.V
    a=np.zeros((len(h),len(cols)),complex)
    for i,j,k in permutations(range(3)):
        a+=P[s[:,0,None],p[:,i]]*P[s[:,1,None],p[:,j]]*P[s[:,2,None],p[:,k]]
    # The sum over all six ordered positions counts an orbit member
    # once, twice, or six times according to its stabilizer.
    a/=np.where(p[:,0]==p[:,2],6,np.where((p[:,0]==p[:,1])|(p[:,1]==p[:,2]),2,1))
    return a
def discretize(e,t,scale,active=640,ncols=8192):
    target=scale/t
    y=e.plan.apply((1/t)*e.delta,e.Vi)
    y=np.asarray(e.change.to_monomial(y),complex)
    assert max(abs(y.imag))<1.e-6
    x=np.rint(y.real*scale).astype(np.int64)
    if __import__('os').environ['SERIES']=='rs_round':
        return x.reshape(1,-1),[]
    h=e.heads;w=norms(e)[h]
    rng=np.random.default_rng(98271)
    cols=rng.choice(e.A.n,ncols,replace=False)
    order=h[np.argsort(-abs(t[h]),kind='stable')]
    focus=order[:active]
    A=table(e,focus,cols)
    # A unit update can be evaluated before applying the full tensor.
    ref=approx(e,x);delta=np.zeros(e.A.n,np.int64);delta[cols[:4]]=[1,-1,1,2]
    assert max(abs(approx(e,delta)[focus]-A[:,:4]@delta[cols[:4]]))<1e-6
    A/=target[focus,None]
    b=(target[focus]-ref[focus])/target[focus]
    M=np.ascontiguousarray(np.column_stack((A.T.real,A.T.imag)))
    del A
    r=np.r_[b.real,b.imag];y0=x.copy()
    norms2=np.einsum('ij,ij->i',M,M);history=[]
    def record(it):
        z=approx(e,x)
        diff=abs(1-z[h]/target[h])
        eff=abs(w*z[h]/scale)
        assert max(abs((1-z[focus]/target[focus])-(r[:active]+1j*r[active:])))<1e-6
        v=x-y0
        history.append(dict(iteration=it,peak=float(max(diff)),effective=float(max(eff)),RMS=float(np.mean(diff**2)**.5),
            max_high=float(np.max(abs(r[:active]+1j*r[active:]))),squared_correction=int(v@v),changed=int(np.count_nonzero(v))))
    record(0);best=history[0]['peak'];mask=x.copy()
    for j in range(1,17):
        changed=0;block=128 if j<7 else 64
        for i in range(0,len(cols),block):
            a=M[i:i+block];v=a@r
            score=2*np.abs(v)-norms2[i:i+block]
            k=int(np.argmax(score))
            if score[k]<=0:continue
            sign=1 if v[k]>0 else -1
            x[cols[i+k]]+=sign;r-=sign*a[k];changed+=1
        if j in (1,2,4,6,9,12,16) or not changed:
            record(j)
            if history[-1]['peak']<best:
                best=history[-1]['peak'];mask=x.copy()
        if not changed:break
    return mask.reshape(1,-1),history
