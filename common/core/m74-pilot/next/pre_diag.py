"""Prepare plaintext spectra once. The NTT worker pool holds one scratch bank."""
from run import *
from raw_map import convert,table
class Diagonals:
    def __init__(self):
        self.workers=int(os.getenv('RS_TEAM','48'))
        self.lib=L=c.CDLL('next/diags.so')
        v=c.c_void_p;i=c.c_int
        L.diag_compile.argtypes=[i]*3+[v]*4
        L.diag_run.argtypes=[i]*5+[v]*6
        self.plans={}
        if hasattr(op,'bank'):self.scratch=op.bank.buf
        else:
            v=np.empty(128*F+8,np.uint64)
            r=(-v.ctypes.data//8)%8
            self.scratch=v[r:r+128*F]
        assert self.scratch.ctypes.data%64==0 and F==585200
        jobs=[('phase',Q//E,M[0]),('entry',M[-1],M[-1]),('mask',q**3,q*q)]
        if cfg.get('terminal_unit'):jobs.append(('last',q**3,q*q))
        if cfg.get('ordinary_entry'):jobs.append(('G0',q*q,q))
        for name,m,n in jobs:
            if name=='mask' and (cfg.get('scalar_exit') or cfg.get('cross')):continue
            plain,peak=projections[name];lanes=len(plain.data)
            assert not np.any(plain.data[:,1])
            bound=36*64*2*N*(m//2)*peak*(2 if name=='phase' else 1)
            ps=tuple(ensure_primes(A,bound));T=math.prod(ps)
            assert T>bound*2 and len(ps)<25
            w=np.asarray([A.schur.kernels[j].omega for j in range(len(ps))],np.uint64)
            pr=np.asarray(ps,np.uint64)
            v=op.rns(plain.data[:,0],ps)
            h=np.empty((len(ps),lanes,F),np.uint64)
            status=L.diag_compile(len(ps),lanes,self.workers,*(a.ctypes.data for a in (pr,w,v,h)))
            assert not status,status
            self.plans[name]=(m,n,lanes,ps,pr,w,h,bound)
            table(ps,m,n)
        self.size=sum(a[6].nbytes for a in self.plans.values())
    def apply(self,name,y,m,n,stat):
        u,r,lanes,ps,pr,w,h,bound=self.plans[name]
        assert m==u and r==n and y.shape==(lanes,2,N,extent(m))
        y=np.ascontiguousarray(y)
        res=np.empty((len(ps),lanes,2,N),np.uint64)
        status=self.lib.diag_run(len(ps),lanes,extent(m),int(name=='phase'),self.workers,
            *(a.ctypes.data for a in (pr,w,y,h,self.scratch,res)))
        assert not status,status
        t=now()
        rc,z=convert(res,ps,m,n)
        stat.update(diagonal_primes=len(ps),diagonal_fallback=bool(rc),diagonal_round_s=now()-t)
        if rc or os.getenv('RS_AUDIT_DIAG')=='1':
            ref=diag(name,y,m,n)
            if rc:return ref
            assert np.array_equal(z,ref),(name,int(np.count_nonzero(z!=ref)))
        return z
