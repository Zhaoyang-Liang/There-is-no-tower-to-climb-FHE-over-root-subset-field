"""Joint products, projected square keys and remainder-only level drops."""
from run import *
if os.getenv('RS_ADD')=='1':
    from joined_drop import Flow
elif os.getenv('RS_QUOTIENT')=='1':
    from fraction_flow import Flow
else:
    from residue_flow import Flow
from joint74 import Joined
from relins import project
from types import SimpleNamespace
if os.getenv("RS_BORDER")=="1":
    F=528888
    native_roots=dict(zip(plan['primes'],plan['border']))
    assert all(pow(w,144,p)==1 and pow(w,72,p)!=1 and pow(w,48,p)!=1 for p,w in native_roots.items())
class Spectra:
    f=F
    def __init__(self):
        self.lib=c.CDLL(os.environ.get('RS_SPECTRAL_LIB',os.environ.get('RS_FLOW_LIB','port/flow.so')))
        if hasattr(self.lib,'spectrum_size'):assert self.lib.spectrum_size()==F
        self.lib.flow_delta.argtypes=[word,word,arr]
        self.lib.flow_key.argtypes=[word,word,arr,arr]
        self.lib.flow_raw.argtypes=[word,word,arr,integer,integer,arr,arr,arr]
        self.lib.flow_switch.argtypes=[word,word,arr,arr,integer,arr,word,arr]
        self.inv={p:np.empty(F,np.uint64) for p in native_roots}
        def one(j):
            p,w=list(native_roots.items())[j]
            assert self.lib.flow_delta(p,w,self.inv[p])==0
        parallel(one,len(self.inv))
        self.keys={}
    def key(self,item,K):
        d=item.d;ps=item.ps
        if os.getenv("RS_SHORT")=="1" and d==2:
            assert os.getenv("RS_BATCH")=="1"
            import subkey
            self.keys[K]=subkey.key(op,item,K,self.lib,F,parallel)
            return
        v=project(op,K,d,ps)
        buf=np.empty((len(ps),d,2,F),np.uint64)
        def work(t):
            j,k=divmod(t,d)
            assert not self.lib.flow_key(ps[j],item.ws[j],v[j,k],buf[j,k])
        parallel(work,len(ps)*d)
        self.keys[K]=buf
    def raw(self,rv,ps,count,mode,z,tmp,mono=0):
        assert mono==0 and rv.flags.c_contiguous and rv.shape==(len(ps),2,count*(2 if mode else 4),N)
        def work(t):
            j,h=divmod(t,2)
            p=ps[j]
            assert not self.lib.flow_raw(p,native_roots[p],rv[j,h],count,mode,self.inv[p],tmp[j,h],z[j,h])
        parallel(work,len(ps)*2)
    def raw_group(self,rv,ps,index,z,tmp):
        def work(t):
            j,h=divmod(t,len(index)*2)
            p=ps[j];ix,count,mode,neg=index[h//2]
            a=np.ascontiguousarray(rv[j,h%2,ix,:])
            assert len(a)==count*(2 if mode else 4)
            assert not self.lib.flow_raw(p,native_roots[p],a,count,mode,self.inv[p],tmp[j,h],z[j,h])
            if neg:
                for x in (tmp[j,h],z[j,h]):
                    np.subtract(np.uint64(p),x,out=x,where=x!=0)
        parallel(work,len(ps)*len(index)*2)
    def switch(self,rows,K,join,residue_out):
        item=op.joined.plans[K];h,mult=join;keys=self.keys[K]
        assert residue_out and len(h)==item.count
        d=item.d;nt=len(item.ps)
        if type(rows)==tuple:
            tag,x=rows;lanes=x.shape[1]
            assert tag=='residues' and x.shape==(nt,lanes,d,N)
        else:
            lanes=len(rows)
            x=op.rns(op.digits(rows,d),item.ps)
        if hasattr(op,'bank'):return op.bank.apply(x,item,keys,h,mult)
        res=np.empty((nt,lanes,2,N),np.uint64)
        def work(t):
            j,l=divmod(t,lanes)
            p=item.ps[j]
            hold=h[j,l] if j<item.count else h[0,l]
            assert not self.lib.flow_switch(p,item.ws[j],x[j,l],keys[j],d,hold,mult%p,res[j,l])
        parallel(work,nt*lanes)
        return res
def prepare():
    op.spec=SimpleNamespace(name='wide119',mode='complex')
    op.tree=True;op.moved={}
    op.rowplans={}
    for K in op.L:
        d=1
        while G**d<K:d+=1
        op.rowplans[K]=NS(d=d,bound=d*(min(K,G)//2),prior=d,wide=False)
    sp=op.native_split=Spectra()
    op.joined=Joined(op,32)
    op.projection=op.joined.projections
    for K,item in op.joined.plans.items():sp.key(item,K)
    keys=list(op.joined.plans.values())
    print('joint row/primes',[(z.d,len(z.ps)) for z in keys],flush=True)
    op.switch=sp.switch
    op.direct_split=os.getenv('RS_DIGITS')=='1'
    if op.direct_split:
        import split_rns
        split_rns.lib()
        for j,k in enumerate(op.L):
            item=op.joined.plans[k]
            split_rns.tables(tuple(op.native_map[op.M[j]]),tuple(item.ps),int(op.ev.base),int(k),item.d,-1 if j==0 else 1)
    if os.getenv("RS_BATCH")=="1":
        from batcher import Bank
        op.bank=Bank(op,native_roots)
    if os.getenv('RS_SHORT')=='1':
        op.stats['high_row_profile']=[(len(z.ps),z.short,z.guard_bits)for z in keys if z.d==2]
    return Flow(op)
def evaluate(y,flow):
    v=flow.enter(Pair(op.linear([(2,y)],M[0]),0))
    v=factor_program.evaluate(op,flow,v)
    poly=now();times=[]
    for i in range(14-len(op.factor_plan[3])):
        t=now();v=flow.mul([(v,v)]);times.append(now()-t)
    assert v.l==13
    y=op.offset(v,-int(op.S[-1])).data
    return y,poly,times
def load(name,m):
    src=load_pickle(run/('cycle1-'+name+'.pkl'))['cipher']
    assert len(src)==2 and all(x.modulus==m for x in src.values())
    return packed([[x.c0,x.c1] for x in src.values()],m)
if __name__=='__main__':
    ev.sq=loadkey('relin')
    y=load('F3',M[0])
    t=now();flow=prepare();off=now()-t
    print('public spectrum setup',off,flush=True)
    t=now();z,a,times=evaluate(y,flow);secs=now()-t
    expected=load('EvalMod',M[-1])
    assert np.array_equal(z,expected),'different EvalMod ciphertext'
    data=dict(elapsed_s=secs,polynomial_s=a-t,squares_s=times,setup_s=off,
        equal_ciphertext=True,checked_coefficients=4*N,rows=[x.d for x in op.joined.plans.values()],
        counts={k:v for k,v in op.stats.items() if k not in ('group_saved_forwards','raw_forward_count')})
    print(data,flush=True)
    (run/'flow.json').write_text(json.dumps(data,indent=2))

