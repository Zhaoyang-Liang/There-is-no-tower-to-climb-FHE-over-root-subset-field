"""Shared transforms and transform-level work splitting across public residues."""
import ctypes as c,os,numpy as np
class Bank:
    def __init__(self,op,roots):
        self.op=op;self.sp=op.native_split
        self.roots=roots
        self.workers=int(os.getenv('RS_TEAM','48'))
        self.F=F=self.sp.f
        self.N=op.N
        assert self.N==64824 and F in (585200,528888)
        self.limit=576 if os.getenv('RS_AUX48')=='1' else 512
        self.tmp=tmp=np.empty(self.limit*F+8,np.uint64)
        start=(-tmp.ctypes.data//8)%8
        self.buf=tmp[start:start+self.limit*F]
        L=self.L=c.CDLL(os.getenv('RS_BATCH_LIB','next/batch.so'))
        if hasattr(L,'spectrum_size'):assert L.spectrum_size()==F
        i,v=c.c_int,c.c_void_p
        L.batch_eval.argtypes=[i]*4+[v]*9
        self.short=os.getenv('RS_SHORT')=='1'
        if self.short:L.batch_switch_nested.argtypes=[i]*6+[v]*9
        else:L.batch_switch.argtypes=[i]*5+[v]*9
        L.touch_public.argtypes=[v,c.c_size_t,i];L.touch_public.restype=None
        L.touch_public(self.buf.ctypes.data,self.buf.size,self.workers)
        self.detail=[]
        if os.getenv("RS_WEIGHT")=="1":
            import compile_weights
            compile_weights.prepare(self)
        if os.getenv('RS_HOLD')=='1':
            # Only one layer's partial product is alive at a time. Neither
            # orientation nor size of the public key changes.
            self.hold=hold=np.empty((16*8*2*F,),np.uint64)
            L.touch_public(hold.ctypes.data,hold.size,self.workers)
            def allocate(lanes,K):
                nt=op.joined.plans[K].count
                assert nt<=16 and lanes<=8
                return hold[:nt*lanes*2*F].reshape(nt,lanes,2,F)
            op.joined.hold=allocate
    def run(self,data,ps,idx,y,tmp):
        lib=self.L;nt=len(ps)
        g=len(idx);n=len(data)
        assert all(x.dtype==np.uint64 and x.flags.c_contiguous and x.shape==(nt,2,2,self.N)for x in data)
        assert y.shape==(nt,2*g,self.N) and tmp.shape==(nt,2*g,2,self.F)
        assert nt*2*(2*n+g)<=self.limit and tmp.flags.c_contiguous and y.flags.c_contiguous
        ids=np.zeros((g,18),np.int32)
        for i,(ix,count,mode,neg) in enumerate(idx):
            ids[i,0]=count;ids[i,1]=neg
            x=ix[::2]//2
            if mode:x=np.repeat(x,2)
            assert len(x)==2*count
            ids[i,2:2+len(x)]=x
        inp=(c.c_void_p*n)(*(a.ctypes.data for a in data))
        inv=(c.c_void_p*nt)(*(self.sp.inv[p].ctypes.data for p in ps))
        measures=np.zeros(3)
        p=np.asarray(ps,np.uint64);w=np.asarray([self.roots[q] for q in ps],np.uint64)
        rc=lib.batch_eval(nt,n,g,self.workers,p.ctypes.data,w.ctypes.data,inp,ids.ctypes.data,inv,
                   self.buf.ctypes.data,tmp.ctypes.data,y.ctypes.data,measures.ctypes.data)
        assert rc==0,rc
        self.detail.append(['raw',nt,n,g,*measures.tolist()])
    def apply(self,x,item,keys,h,mult):
        nt,lanes,d,n=x.shape
        assert n==self.N and x.flags.c_contiguous and nt==len(item.ps) and d==item.d
        assert h.shape==(item.count,lanes,2,self.F) and keys.shape==(nt,d,2,self.F)
        assert nt*lanes*(d+2)<=self.limit and keys.flags.c_contiguous and h.flags.c_contiguous
        res=np.empty((nt,lanes,2,n),np.uint64)
        p=np.asarray(item.ps,np.uint64);w=np.asarray(item.ws,np.uint64)
        if hasattr(self,'weights'):
            assert abs(mult)==item.mult
            factors=self.weights[item.m]
        else:factors=np.array([mult%q for q in item.ps],np.uint64)
        t=np.zeros(3)
        arg=(nt,lanes,d,item.count,self.workers,
             *(a.ctypes.data for a in (p,w,x,keys,h,factors,self.buf,res,t)))
        if self.short:
            limit=getattr(item,'short',nt)
            assert limit==nt or d==2
            self.op.stats['saved_high_transforms']+=(nt-limit)*lanes
            if hasattr(self,'weights'):
                rc=self.L.batch_switch_nested(1 if mult>0 else -1,limit,*arg)
            else:rc=self.L.batch_switch_nested(limit,*arg)
        else:rc=self.L.batch_switch(*arg)
        assert rc==0,rc
        self.detail.append(['switch',nt,lanes,d,*t.tolist()])
        return res
def edit_flow(s,edit):
    s=edit(s,"        rv=data[0] if len(data)==1 else np.concatenate(data,axis=2)","")
    s=edit(s,"        op.native_split.raw(rv,ps,len(terms),mode,z,tmp,mono=0)","""        if hasattr(op,'bank'):
            ix=np.arange(2*len(data),dtype=np.int32)
            op.bank.run(data,ps,[(ix,len(terms),mode,0)],z,tmp)
        else:
            rv=data[0] if len(data)==1 else np.concatenate(data,axis=2)
            op.native_split.raw(rv,ps,len(terms),mode,z,tmp,mono=0)""")
    s=edit(s,'        rv=np.concatenate([x.data for x in bank],axis=2)','')
    s=edit(s,'        op.native_split.raw_group(rv,ps,index,z,h)\\n        del rv'.replace('\\n','\n'),"""        if hasattr(op,'bank'):
            op.bank.run([x.data for x in bank],ps,index,z,h)
        else:
            rv=np.concatenate([x.data for x in bank],axis=2)
            op.native_split.raw_group(rv,ps,index,z,h)
            del rv""")
    s=edit(s,'            v=np.ascontiguousarray(out[:,2*i:2*i+2])',"""            v=out[:,2*i:2*i+2]
            if not getattr(self,'stride_ok',False):v=np.ascontiguousarray(v)""")
    return s
