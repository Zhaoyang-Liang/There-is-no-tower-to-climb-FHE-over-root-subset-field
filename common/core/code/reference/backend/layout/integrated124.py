"""Full-width native public weights, public-only evaluator. Every bound uses the actual Schur row norm."""
from project124 import *
from axes122 import Joint,initial,layout_flow,reference
from life123 import Lifetime,Products,twin
from weights123 import native_weight,array_parts
from types import SimpleNamespace
import resource,psutil,gc
BASE=Path(__file__).resolve().parent
PACK=BASE/'bundle'
rec=BASE/'records'
@lru_cache(None)
def normlib():
    body=r"""
#include <cstdint>
using I=__int128_t;
extern "C" int norm124(int n,int r,const int64_t *src,const int64_t *lo,const int64_t *hi,int wide,uint64_t *out){
   if(n<1||n>41664||r<1||r>183)return 1;
   for(int a=0;a<6*n;a++)if(src[a]<0||src[a]>n)return 2;
   I total=0;
   for(int j=0;j<r;j++)for(int k=0;k<n;k++){
       I z=0;
       for(int t=0;t<6;t++){
          auto u=src[6*k+t];if(u==n)continue;
          int i=j*n+u;I x=I(lo[i])+(wide?I(hi[i])*(I(1)<<32):0);
          z+=(t<3?x:-x);
       }
       total+=(z<0?-z:z);
   }
   out[0]=uint64_t(total);out[1]=uint64_t(total>>64);return 0;
}
"""
    with tempfile.TemporaryDirectory() as td:
        f=Path(td)/'norm.cpp';f.write_text(body)
        lib=build_cpp(f)
    ptr=ctypes.c_void_p
    lib.norm124.argtypes=[integer,integer,ptr,ptr,ptr,integer,ptr]
    return lib
def norms(folder,e,sm):
    stem=folder/'weights'/e['name']
    values={s:np.load(str(stem)+'-'+s+'.npy',mmap_mode='r',allow_pickle=False) for s in array_parts(read(stem.with_suffix('.json')))}
    def one(k):
        x=values[k];wide=k+'-high' in values;y=values.get(k+'-high',x)
        z=np.zeros(2,np.uint64)
        check(x.shape==y.shape and all(t.flags.c_contiguous and t.dtype==np.int64 for t in [x,y]) and x.shape[-1]==len(sm),'public storage')
        check(not normlib().norm124(len(sm),x.size//len(sm),sm.ctypes.data,x.ctypes.data,y.ctypes.data,int(wide),z.ctypes.data),'norm')
        return int(z[0])+(int(z[1])<<64)
    return one('v'),one('w')
def capture124(ev,inputs,entries,labels,stage):
    start=monotonic()
    A=ev.A;N=A.n;d=ev.B.d;g=len(labels);root=Path(ev.root)
    ids=sorted({e['input'] for e in entries})
    M=inputs[ids[0]].modulus
    check(all(inputs[i].modulus==M for i in ids),'mixed levels')
    pairs=[(inputs[i].c0,inputs[i].c1) for i in ids]
    mx=[max(abs(int(v)) for r in x for v in r) for x in pairs]
    size=[max(sum(abs(int(v)) for v in r) for r in x) for x in pairs]
    sm=np.ascontiguousarray(np.asarray(ev.src).T,dtype=np.int64)
    # Only a verified signed identity within this group may be reused.
    table={e['name']:e for e in entries};reps={};weights=[];vs=[];ws=[];edges=[];rows=[0]*g;direct=[0]*g
    for e in entries:
        meta=read(root/'weights'/(e['name']+'.json'))
        name=meta.get('alias_of')
        sign=int(meta.get('alias_multiplier',1))
        key=e['name']
        if stage==1 and name in table and sign in [-1,1] and (root/'weights-checked.json').exists():
            key=name
        else:sign=1
        if key not in reps:
            reps[key]=len(weights);weights.append(table[key])
            vnorm,wnorm=norms(root,table[key],sm)
            vs.append(vnorm);ws.append(wnorm)
        k=reps[key];i=ids.index(e['input']);o=labels.index(e['output'])
        rows[o]+=ws[k]*size[i];direct[o]+=vs[k]*mx[i];edges.append((k,i,o,sign))
    check(max(rows)>0,'empty trace')
    dbound=384*max(direct)
    bound=max(dbound,ev.trace_bound(rows,ws,edges,pairs))
    ps=ensure_primes(A,bound);nt=len(ps)
    edges=np.asarray(sorted(edges),np.int32)
    z=np.zeros((g,2,N),dtype=object)
    cc,keep=ev.inputs122.prepare(pairs,ps)
    rss=psutil.Process().memory_info().rss
    trace_bytes=8*nt*g*(3+d)*N
    per=8*len(weights)*(1+d)*N
    lim=min(ev.budget-rss,psutil.virtual_memory().available*8//10)
    chunk=min(nt,int((lim-trace_bytes-2*2**30)//(per+8*(1+d)*N))) if A.m==64 else nt
    check(chunk>0,'memory: reduce trace group')
    trace=np.empty((nt,g,d+1,N),dtype=np.uint64)
    dr=np.empty((nt,2*g*N),dtype=np.uint64)
    log=dict(prepare=monotonic()-start,primes=nt,chunk=chunk,trace_bytes=trace_bytes,edges=len(edges),weights=len(weights),labels=labels,public_s=0.,kernel_s=0.)
    if A.m==64:print('trace group',log,flush=True)
    for offset in range(0,nt,chunk):
        t=monotonic()
        selected=ps[offset:offset+chunk]
        W=np.empty((len(selected),len(weights),d*N),np.uint64)
        D=np.empty((len(selected),len(weights),N),np.uint64)
        for k,e in enumerate(weights):
            v,wgt=native_weight(root,e,np.asarray(ev.src),selected)
            D[:,k]=v;W[:,k]=wgt
            del v,wgt
        log['public_s']+=monotonic()-t
        t=monotonic()
        def one(l):
            j=offset+l;p=ps[j]
            rc=ev.joint_lib.joint_layer(A.m,p,A.schur.kernels[j].omega,W[l],len(weights),0,cc[j],len(pairs),g,edges,len(edges),trace[j],D[l],len(weights),edges,len(edges),ev.ks_special_prime%p,dr[j],0,1)
            check(not rc,'trace')
        ev.parallel(one,len(selected))
        log['kernel_s']+=monotonic()-t
        del W,D
    if dbound:z+=A.from_schur(reconstruct(dr,ps,dbound,M).reshape(2*g,N)).reshape(g,2,N)
    z[:,0]+=A.from_schur(reconstruct(trace[:,:,0,:].reshape(nt,-1),ps,bound,M).reshape(g,N))
    log['seconds']=monotonic()-start
    return SimpleNamespace(moments=trace,labels=labels,M=M,z=z,ps=ps,bound=bound,detail=log)
class Full(Joint):
    def __init__(self,ev,project=False):
        super().__init__(ev)
        attach123(self,4)
        if project:self.plan.lib=self.ev.joint_lib=projection()
    def layer(self,s,inputs):
        ev=self.ev;cfg=ev.cfg
        dr,i,nin,nout=layout_flow(cfg)[s]
        check(sorted(inputs)==list(range(nin)),'missing input')
        ev.layer_id=dr,i
        groups=[];t=monotonic()
        self.plan.begin(inputs)
        try:
            for first in range(0,nout,2):
                labels=list(range(first,min(first+2,nout)))
                e=[v for v in cfg['stages'][dr][i] if v['output'] in labels]
                a=capture124(ev,inputs,e,labels,i)
                groups.append(a)
                if cfg['m']==64:print('group completed',a.detail,flush=True)
        finally:cache=self.plan.end()
        stats=dict(trace_s=monotonic()-t,groups=[a.detail for a in groups],inputs=cache)
        result=self.join(groups,runner.weight_scale(cfg,dr,i),stats)
        stats['wall']=monotonic()-t
        return result,stats
