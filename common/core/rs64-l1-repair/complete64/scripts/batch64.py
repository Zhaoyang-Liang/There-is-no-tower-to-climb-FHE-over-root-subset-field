"""dc24 style grouped calls with core27's spectrum order and join weights."""
import ctypes as c
import numpy as np

def pointers(arrays):
    return (c.c_void_p*len(arrays))(*(x.ctypes.data for x in arrays))
def shape(x,s):
    assert x.dtype==np.uint64 and x.shape==s and x.flags.c_contiguous
# The fixed wide119 schedule at m=64. Each tuple covers all 13 EvalMod levels.
DIGITS=(7,6,6,5,5,5,4,4,3,3,3,2,2)
SWITCH_PRIMES=(19,18,17,16,15,14,13,12,11,10,9,8,8)
class Bank:
    def __init__(self,op):
        sp=op.native_split
        self.op=op
        self.sp=sp
        self.L=L=sp.lib
        assert sp.coadd and sp.coset and sp.m==64 and sp.n==41664 and sp.f==341376
        self.buf=sp.workspace
        shape(self.buf,(len(self.buf),sp.f))
        self.workers=op.ev.threads
        L.port_raw.argtypes=[c.c_int]*4+[c.c_void_p]*9
        L.port_switch.argtypes=[c.c_int]*6+[c.c_void_p]*9
        plans=[op.joined.plans[k] for k in op.L]
        assert len(sp.ps)==16 and all(a.d==op.rowplans[k].d and 1<=a.d<=15 for k,a in zip(op.L,plans))
        assert all(a.count<=len(a.ps)<=32 for a in plans)
        assert tuple(a.count for a in plans)==tuple(range(16,3,-1))
        self.raw_basis={}
        self.basis={}
        for k,a in op.joined.plans.items():
            assert a.ps[:a.count]==sp.ps[:a.count] and a.ws[:a.count]==sp.w[:a.count]
            self.raw_basis[tuple(a.ps[:a.count])]=(np.asarray(a.ps[:a.count],np.uint64),np.asarray(a.ws[:a.count],np.uint64))
            self.basis[k]=(np.asarray(a.ps,np.uint64),np.asarray(a.ws,np.uint64),pointers(a.kernel.weighted))
        self.hold=np.empty((len(sp.ps)*8,2,sp.f),np.uint64)
        op.ev.parallel(lambda j:self.hold[j].fill(0),len(self.hold))
        def allocate(lanes,k):
            nt=op.joined.plans[k].count
            assert 1<=lanes<=8
            return self.hold[:nt*lanes].reshape(nt,lanes,2,sp.f)
        op.joined.hold=allocate
        self.detail=[]
    def run(self,data,ps,idx,out,h):
        nt=len(ps);g=len(idx);n=len(data)
        for x in data:shape(x,(nt,2,2,self.sp.n))
        shape(out,(nt,2*g,self.sp.n))
        shape(h,(nt,2*g,2,self.sp.f))
        need=nt*2*(2*n+g)
        assert 1<=n<=16 and 1<=g<=4 and need<=len(self.buf),(n,g,need)
        ids=np.zeros((g,18),np.int32)
        for i,(ix,count,mode,neg) in enumerate(idx):
            assert mode in (0,1) and neg in (0,1) and 1<=count<=8
            assert np.all(ix[::2]%2==0) and np.array_equal(ix[1::2],ix[::2]+1)
            x=ix[::2]//2
            if mode:x=np.repeat(x,2)
            assert len(x)==2*count
            ids[i,:2]=count,neg
            ids[i,2:2+2*count]=x
        p,w=self.raw_basis[tuple(ps)]
        t=np.zeros(3)
        rc=self.L.port_raw(nt,n,g,self.workers,p.ctypes.data,w.ctypes.data,pointers(data),ids.ctypes.data,
                 self.sp.norm.ctypes.data,self.buf.ctypes.data,h.ctypes.data,out.ctypes.data,t.ctypes.data)
        if rc:raise ValueError(('port_raw',rc))
        self.detail.append(['raw',nt,n,g,t])
    def apply(self,digits,keys,k,join):
        nt,lanes,d,n=digits.shape
        item=self.op.joined.plans[k]
        h,mult=join
        assert abs(mult)==item.mult and d==item.d and n==self.sp.n and nt==len(item.ps)
        shape(digits,(nt,lanes,d,n));shape(keys,(nt,d,2,self.sp.f));shape(h,(item.count,lanes,2,self.sp.f))
        assert nt*lanes*(d+2)<=len(self.buf),(nt,lanes,d)
        out=np.empty((nt,lanes,2,n),np.uint64)
        p,w,weight=self.basis[k]
        t=np.zeros(3)
        rc=self.L.port_switch(nt,lanes,d,item.count,self.workers,int(mult<0),p.ctypes.data,w.ctypes.data,
            digits.ctypes.data,keys.ctypes.data,h.ctypes.data,weight,self.buf.ctypes.data,out.ctypes.data,t.ctypes.data)
        if rc:raise ValueError(('port_switch',rc))
        self.detail.append(['switch',nt,lanes,d,t])
        return out

