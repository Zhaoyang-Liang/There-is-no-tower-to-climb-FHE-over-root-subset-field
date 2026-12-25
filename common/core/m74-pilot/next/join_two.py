"""A single row suffices for the square between refreshes. No secret is used."""
from run import *
from relins import round_guard,project
import run as driver
import ctypes
def arithmetic():
    path=os.environ.get('RS_RAW_LIB','next/fast60.so')
    driver.lib=lib=ctypes.CDLL(path)
    lib.raw74.argtypes=lib.dot74.argtypes=[word,word,arr,arr,integer,integer,arr]
    lib.finish74.argtypes=[word,word,arr,arr]
    return path
class Between:
    def __init__(self):
        self.K=K=q*q
        assert K<G and Q%K==0
        self.b=b=384*N*6*(K//2)*op.convert.row_sum
        self.ps=ps=ensure_primes(A,(K*b)<<31)
        self.T=T=math.prod(ps)
        assert T>=(K*b)<<32
        op.projection[K]=(T,ps)
        v=project(op,K,1,ps)
        self.keys=np.empty((len(ps),2,F),np.uint64)
        L=self.lib=ctypes.CDLL(os.environ.get('RS_FLOW_LIB','next/fast60.so'))
        L.flow_key.argtypes=[word,word,arr,arr]
        L.flow_switch.argtypes=[word,word,arr,arr,integer,arr,word,arr]
        def work(j):
            assert not L.flow_key(ps[j],A.schur.kernels[j].omega,v[j],self.keys[j])
        parallel(work,len(ps))
        t=int(cfg['t0']);assert t==cfg['t0']
        self.t=t
        C=CapacityEmbedding(A)
        layout=cfg['message_layout'];scale=np.longdouble(maps['B']['mask_scale'])
        if cfg.get('terminal_unit'):
            assert layout.startswith('terminal-')
            # Public final mask defines the weight of the second input.
            last=np.load(root/'B4last.npy',allow_pickle=False)
            assert last.dtype==np.int64 and last.shape==(1,N)
            beta=ExtendedCapacityEmbedding(A).decode(last[0].astype(object),scale)
            assert min(abs(beta))>1e-4
            gain=1/beta
            if cfg.get('box'):
                active=np.zeros(N,bool)
                ids=np.asarray(cfg['message_heads'])
                active[ids]=True;active[C.conjugate[ids]]=True
                gain[~active]=0
        elif layout.startswith('tracked-'):
            from rotate import weights
            from public_gain import norms
            h=np.asarray(cfg['message_heads'])
            w=weights(C,norms(C),int(layout.split('-')[1]))
            gain=np.zeros(N,complex)
            gain[h]=w[h]**2;gain[C.conjugate[h]]=gain[h].conj()
        elif layout.startswith('cascade'):
            # Public B4 alone defines the output coordinate weight.
            EE=ExtendedCapacityEmbedding(A)
            lam=EE.decode(co.project[0],scale)
            gain=1/(lam*lam)
            assert not np.any(abs(lam)<1e-4)
        else:
            assert layout=='flat'
            gain=np.zeros(N,complex)
            h=np.array(cfg['message_heads']);gain[h]=1;gain[C.conjugate[h]]=1
        z=C.encode(.05*gain,q/t)
        self.offset=packed([[A.normalize(z,q),np.zeros_like(z)]],q)
    def relinearize(self,rows):
        K=self.K;ps=self.ps;T=self.T
        assert rows.shape[:2]==(1,N)
        x=op.rns(op.digits(rows,1),ps)
        res=np.empty((len(ps),1,2,N),np.uint64)
        empty=np.zeros(2*F,np.uint64)
        def work(j):
            assert not self.lib.flow_switch(ps[j],A.schur.kernels[j].omega,x[j,0],self.keys[j],1,empty,0,res[j,0])
        parallel(work,len(ps))
        v=op.recover(res,ps,T//2,T)
        out=round_guard(op,v,K,T,self.b)
        assert out is not None
        return out
    def operate(self,y,info,verify=False,partner=None):
        t=now();x=Pair(y,0);M=self.K
        rhs=x if partner is None else Pair(partner,0)
        h=op.linear([(self.t,op.raw([(x,rhs)],M,False))],M)
        t1=now()
        z=self.relinearize(h[:,2]);t2=now()
        if verify:
            op.rowplans[M]=NS(d=1,bound=M//2,prior=1,wide=False)
            cache=op.projection.pop(M)
            ref=Ops.switch(op,h[:,2],M)
            op.projection[M]=cache
            assert np.array_equal(z,ref)
            print(2*N,'link coefficients match the full QP product')
        r=op.linear([(1,h[:,:2]),(1,z)],q,before=M,den=q)
        v=op.linear([(1,r),(1,self.offset)],q)
        info.update(square_s=t1-t,relinearize_s=t2-t1,scale_add_s=now()-t2,projected_primes=len(self.ps))
        if partner is not None:info['cross_product_s']=info.pop('square_s')
        return v
if __name__=='__main__':
    ev.sq=loadkey('relin')
    a=Between()
    v=load_pickle(root/'input.pkl')['cipher'];w=packed([[v.c0,v.c1]],q*q)
    info={};x=a.operate(w,info,True)
    print('switch ok')
    arithmetic();assert np.array_equal(x,a.operate(w,{}))
    print('fast inverse agrees')
