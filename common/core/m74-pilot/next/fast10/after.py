"""Restore the existing join_two.Between public projection for all ten products.
The two operands share a modulus and scale. Keep the pilot's single final round.
"""
from run import *
from relins import project,round_guard
from phase import write,fingerprint
import resource
prior=Path('next/depth10/private')
class Between:
    def __init__(self,i):
        self.level=i
        m=self.m=q*r**i
        n=self.n=m//r
        K=self.K=m if Q%m==0 else q**3*H
        assert Q%K==0 and K>=m and K%n==0 and (K==m)==(i!=10)
        d=self.d=1 if K<G else 2
        assert G**(d-1)<K<G**d
        bound=self.bound=384*N*6*d*(min(K,G)//2)*op.convert.row_sum
        self.ps=ps=ensure_primes(A,(n*bound)<<31)
        self.T=T=math.prod(ps)
        assert T>=(n*bound)<<32
        op.projection[K]=(T,ps)
        v=project(op,K,d,ps)
        del op.projection[K]
        self.keys=np.empty((len(ps),d,2,F),np.uint64)
        L=self.lib=c.CDLL(os.environ['RS_FLOW_LIB'])
        L.flow_key.argtypes=[word,word,arr,arr]
        L.flow_switch.argtypes=[word,word,arr,arr,integer,arr,word,arr]
        self.empty=np.zeros(2*F,np.uint64)
        def work(j):
            z,h=divmod(j,d)
            assert not L.flow_key(ps[z],A.schur.kernels[z].omega,v[z,h],self.keys[z,h])
        parallel(work,len(ps)*d)
        self.guard=math.log2(T/(n*bound))
    def switched(self,u):
        x=op.rns(op.digits(u,self.d),self.ps)
        res=np.empty((len(self.ps),1,2,N),np.uint64)
        def work(j):
            assert not self.lib.flow_switch(self.ps[j],A.schur.kernels[j].omega,x[j,0],self.keys[j],self.d,self.empty,0,res[j,0])
        parallel(work,len(self.ps))
        return op.recover(res,self.ps,self.T//2,self.T)
    def operate(self,y,z):
        m,n,K,T=self.m,self.n,self.K,self.T
        assert y.shape==z.shape==(1,2,N,extent(m)) and np.any(z[:,1])
        a=stamp()
        raw=op.raw([(Pair(y,0),Pair(z,0))],m,False)
        b1=stamp()
        u=op.linear([(1,raw[:,2])],K,num=K,den=m)
        v=self.switched(u)
        c1=stamp()
        # T * direct + m * projected gives the common numerator at denominator m*T.
        num=op.linear([(T,raw[:,:2]),(m,v)],m*T)
        answer=round_guard(op,num,n,m*T,m*self.bound)
        fallback=answer is None
        if fallback:
            saved=b.lib
            try:
                b.lib=generic
                exact=op.switch(u,K,unrounded=True)
            finally:b.lib=saved
            W=K*P;g=math.gcd(m,W)
            answer=op.linear([(W//g,raw[:,:2]),(m//g,exact)],n,num=n,den=m*(W//g))
        end=stamp()
        return answer,dict(level=self.level,bits=math.log2(m),logK=math.log2(K),guard=self.guard,
            rows=self.d,primes=len(self.ps),fallback=fallback,scale=r,multiply=diff(a,b1),
            relinearize=diff(b1,c1),rescale=diff(c1,end),total=diff(a,end))

def evaluate(variant):
    global generic
    test=variant=='replay'
    assert test or variant=='fresh'
    assert not (run/'results'/(variant+'.json')).exists()
    if test:
        with np.load(prior/'boot.npz',allow_pickle=False) as f:x=f['y']
        assert fingerprint(x)==json.loads((prior/'boot.json').read_text())['hashes']['y']
    else:
        x=restore('boot')['y']
        assert fingerprint(x)==json.loads((run/'results/boot.json').read_text())['output']
    generic=b.lib
    b.lib=c.CDLL(os.environ['RS_FLOW_LIB'])
    b.lib.raw74.argtypes=[word,word,arr,arr,integer,integer,arr]
    io=stamp()
    relin()
    a=stamp()
    bank={i:Between(i) for i in range(10,0,-1)}
    setup=stamp()
    data=dict(expand=diff(io,a),project=diff(a,setup),start=fingerprint(x),spectra_bytes=sum(u.keys.nbytes for u in bank.values()),trials={})
    for name in (['matched'] if test else ['matched','unit']):
        operands=[np.load(prior/f'{name}-{i}.npy',allow_pickle=False) for i in range(10,0,-1)]
        y=x;rows_out=[];ys={}
        for i,z in zip(range(10,0,-1),operands):
            y,row=bank[i].operate(y,z)
            ys['x'+str(i-1)]=y;rows_out.append(row)
        current=dict(timings=rows_out,output=fingerprint(y),units=[fingerprint(v) for v in operands])
        print(variant,name,sum(m['total']['wall_s'] for m in rows_out),'s',sum(m['fallback'] for m in rows_out),'fallbacks',flush=True)
        if test:
            with np.load(prior/(name+'-chain.npz'),allow_pickle=False) as ref:
                misses=[int(np.count_nonzero(np.any(v!=ref[k],axis=-1))) for k,v in ys.items()]
                current.update(mismatches=misses,coefficients=len(ys)*2*N)
                print('mismatches',misses,flush=True)
                assert not any(misses)
        else:
            expected=json.loads((run/'results/replay.json').read_text())['trials']['matched']
            if name=='matched':assert expected['units']==current['units']
            np.savez(out/(name+'-chain.npz'),**ys)
        data['trials'][name]=current
    data['peak_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    write(variant,data)
if __name__=='__main__':evaluate(sys.argv[1])
