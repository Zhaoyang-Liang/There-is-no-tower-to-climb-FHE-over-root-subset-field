"""Lift dc24's checked linear operators to more than two gadget digits.
Store three forward rows at most. Combine partial contractions over the
same CRT moduli before any rounding, including the direct term only once.
"""
from base74 import *
from front_project import Projection
from return74 import ReturnScale
from expand import expand
import keymake as keys,resource,contextlib
def stamp():
    a=resource.getrusage(resource.RUSAGE_SELF)
    return now(),a.ru_utime+a.ru_stime,a.ru_majflt,a.ru_inblock,a.ru_oublock
def diff(a,b):
    return dict(zip(('wall_s','cpu_s','major_faults','in_blocks','out_blocks'),(y-x for x,y in zip(a,b))))
records=[]
@contextlib.contextmanager
def watch(stage,part,kind='online',**detail):
    t=stamp()
    yield
    elapsed=diff(t,stamp())
    records.append(dict(stage=stage,part=part,kind=kind,**elapsed,**detail))
    if elapsed['wall_s']>1:print(stage,part,kind,round(elapsed['wall_s'],3),flush=True)
def memory():
    return int(next(line.split()[1] for line in Path('/proc/meminfo').read_text().splitlines() if line.startswith('MemAvailable:')))*1024
def checkmem(need):
    mem=memory()
    if mem<need+(5<<30):raise MemoryError(('expected peak / free GiB',round(need/2**30,3),round(mem/2**30,3)))
def extract(stage,offset,which):
    table=co.tables[stage][:,offset:offset+2,which]
    if table.shape[1]==1:
        return np.ascontiguousarray(table[:,0])
    a,b=table[0,0],-table[0,1]
    assert np.array_equal(table,np.array([[a,-b],[b,a]])[:len(table)])
    return np.ascontiguousarray([a,b],np.int64)
def pair(stage,offset):return extract(stage,offset,0),extract(stage,offset,1)
def same(u,v):
    assert all(np.array_equal(x,y)for x,y in zip(u,v))
def common():
    base=pair(1,0)
    same(base,pair(0,0));same(base,pair(2,0))
    assert eng.flat['main_factors']==[1]*3
    skip1,skip2=pair(1,2),pair(2,2)
    s=eng.flat['skip_shifts']
    assert s==maps['F']['parameters']['skip_shifts']
    a=NS(engine=eng,ev=ev,Q=Q,gadget=G,depth=rows,fulltop=G//2,merge=True,split=True,
        style=8,lift3=True,factor=[1]*3,skip_peak=(q//2)*max(1<<s[1],E<<s[2]))
    assert a.skip_peak<a.fulltop
    a.projection=Projection(a,36,base[0],[skip1[0],skip2[0]],{1:base[1],0:skip1[1],rows+1:skip2[1]})
    a.blocks=[base,skip1,skip2]
    eng.composed=a
    return a
def backward(tail):
    blocks=[pair(5,0),pair(5,2)] if tail else [pair(3,0),pair(4,2)]
    if not tail:same(blocks[0],pair(4,0))
    v=M[-1]//(D**2 if tail else 1)
    assert Q%v==0 and G<v<G**2
    a=NS(engine=eng,Q=v,gadget=G,depth=2,fulltop=G//2,work=P*v,D=D,blocks=blocks)
    a.projection=ReturnScale(a,36,*zip(*blocks),tail)
    return a
def prepare_row(a,k,ids,label):
    p=a.projection;h=len(p.ps)
    assert keys.W%p.W==0
    shape=(len(ids),h,4,10,74,2632,6)
    checkmem(max(213*2*N*width+3*2**30,math.prod(shape)*8+len(ids)*400000000)+213*2*N*(h+1)*8)
    with watch(label,'load_and_expand','offline',digit=k):
        data=parallel(lambda i:expand(i,k),213)
    with watch(label,'project_keys','offline',digit=k):
        x=p.keys(data,2*N,width)
    del data
    with watch(label,'compose_weights','offline',digit=k):
        W=np.empty(shape,np.uint64)
        p.weights(x,[(j,a.blocks[v][0]) for j,v in enumerate(ids)],{j:a.blocks[v][1] for j,v in enumerate(ids)},k,W)
        L=p.exactlib
        L.fc_tail_pack.argtypes=[c.c_void_p]
        def task(t):
            i,j=divmod(t,h)
            assert L.fc_tail_pack(W[i,j].ctypes.data)==0
        parallel(task,h*len(W))
    return W
def small(row):
    v=op.linear([(1,row)],12*(G//2)+1)
    op.basis(v,True)
    return np.stack([v,np.zeros_like(v)])
def split(a,stage,inputs):
    if stage==0:return {(0,0):small(inputs[0,1])}
    u=op.digits(inputs[:2,1],a.depth)
    z={(0,k):u[:,k] for k in range(a.depth)}
    if stage<3:z[stage,0]=small(inputs[2,1])
    elif stage>3:
        u=op.digits(inputs[2:,1],a.depth)
        z.update({(1,k):u[:,k] for k in range(a.depth)})
    return z
class Partial:
    def __init__(self,a,stage,v,mod,drop):
        self.a=a;self.stage=stage;self.mod=mod;self.drop=drop
        self.label=('F1','F2','F3','B1','B2','B3')[stage]
        p=self.p=a.projection
        self.L=p.exactlib
        self.nt=len(p.ps)
        assert mod%drop==0 and p.Q%mod==0
        with watch(self.label,'direct',primes=self.nt):
            self.lines=co.first_direct(eng,stage,v,mod,p.ps,{},p)
        with watch(self.label,'decompose'):
            self.z=split(a,stage,v)
        self.acc=None
    def apply(self,W,ids):
        p=self.p;nt=self.nt;L=self.L;d=len(ids)
        assert W.shape==(d,nt,4,10,74,2632,6) and W.flags.c_contiguous
        checkmem(d*nt*2*74*11175*8+nt*4*80*74*74*8+600000000)
        with watch(self.label,'digit_transform',prime_rows=nt*d,ids=ids):
            vals=np.stack([self.z.pop(i) for i in ids])
            raw=op.rns(vals,p.ps)
            spec=np.empty((d,nt,2,74,11175),np.uint64)
            def one(t):
                k,j=divmod(t,nt)
                assert L.fc_digits(74,p.ps[j],p.roots[j],raw[j,k],0,148,spec[k,j])==0
            parallel(one,d*nt)
            del raw
        with watch(self.label,'contract',prime_rows=nt*d,ids=ids):
            planes=np.empty((nt,4,80,74,74),np.uint64)
            def task(t):
                h,b=divmod(t,10);j,c1=divmod(h,2)
                assert L.fc_contract(74,p.ps[j],p.roots[j],0,d,W[0,j],spec[0,j],c1,b,planes[j],W.strides[0]//8,spec.strides[0]//8)==0
            parallel(task,nt*20)
            del spec
        with watch(self.label,'combine_residues'):
            res=np.empty((nt,4*N),np.uint64)
            def join(j):
                assert L.fc_join(74,p.ps[j],planes[j],res[j])==0
                if self.acc is not None:
                    res[j]+=self.acc[j]
                    res[j]%=np.uint64(p.ps[j])
            parallel(join,nt)
            self.acc=res
    def finish(self):
        assert not self.z
        p=self.p
        with watch(self.label,'recover_and_check'):
            def combine(j):
                for i in range(self.lines.shape[1]):
                    assert co.directlib.rs_accumulate_first(74,p.ps[j],1,self.lines[j,i],self.acc[j,2*i*N:])==0
            parallel(combine,self.nt)
            v=self.acc.reshape(self.nt,2,2,N)[:,:self.lines.shape[1]]
            u=op.recover(v,p.ps,p.T//2,p.T)
            result=p.finish(u,self.mod,self.drop)
        self.acc=None;self.lines=None
        return result
def describe():
    return {s:{'primes':len(a.projection.ps),'guard':a.projection.meta['guard_actual'],'digits':a.depth}
        for s,a in [('forward',common()),('B12',backward(False)),('B3',backward(True))]}
if __name__=='__main__':print(describe())

