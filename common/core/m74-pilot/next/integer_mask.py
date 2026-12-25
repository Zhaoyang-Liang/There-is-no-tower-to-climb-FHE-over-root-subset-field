"""A discrete least-squares correction of the exit mask, on public data only.
The matrix has a column for adding one unit to a monomial coefficient."""
from full_policy import *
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
    y=e.plan.apply(target*e.delta,e.Vi)
    y=np.asarray(e.change.to_monomial(y),complex)
    assert max(abs(y.imag))<1.e-6
    x=np.rint(y.real).astype(np.int64)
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
if __name__=='__main__':
    m=74;idx=list(combinations(range(m),3));A=SimpleNamespace(m=m,n=len(idx),subsets=idx,index={x:i for i,x in enumerate(idx)})
    e=CapacityEmbedding(A);t,rec,bank=full(e);W=bank[0];h=e.heads
    result=dict(rule=rec,job=os.getenv('SLURM_JOB_ID'),sets=[])
    for ml in [15,17]:
        mask,b=discretize(e,t,2**ml)
        g=2**ml/approx(e,mask[0])
        a=float(np.max(W.T@abs(g[h]))*.3*np.sqrt(2))
        peak=float(max(abs(mask[0]))/2**ml)
        print('mask',ml,a,peak,b[-1],flush=True)
        result['sets'].append(dict(bits=ml,first=a,peak=peak,history=b))
    Path('integer-mask.json').write_text(json.dumps(result,indent=2)+'\n')
