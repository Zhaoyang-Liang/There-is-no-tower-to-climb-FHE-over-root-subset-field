"""One k=3,m=74 bootstrap. Projected two-variable contractions and native RNS products."""
from check import *
from time import perf_counter as now
from types import SimpleNamespace as NS
from concurrent.futures import ThreadPoolExecutor
from kernels import ensure_primes,arr,integer,word
from run_distributed_bootstrap import load_pickle,Cipher,save_pickle
from words import Arithmetic,Pair,packed,unpacked
from products_fast import Packed
from kernel_adapter import key_batch,convert_keys
from packed_keys import PackedKeyRows
from ratio import divisor_after_drop
import phase_rns,local74,bridge74,fitted24,factor_program
import mpmath as mp
mp.mp.dps=120
base=Path(os.environ.get('RS_CASE','next/wide30'))
root=base/'input';run=base/os.environ.get('RS_TRIAL','trial');run.mkdir(exist_ok=True)
cfg=json.loads((root/'manifest.json').read_text())
maps=json.loads((root/'maps.json').read_text())
q,Q,P,G=[int(cfg[k]) for k in ('q','Q','special','base')]
E,E1,D=map(int,cfg['linear_weight_scales']['forward'])
N=64824;F=math.comb(150,3);threads=48
libprobe=c.CDLL(os.environ.get("RS_FLOW_LIB","port/flow.so"))
if hasattr(libprobe,"spectrum_size"):F=libprobe.spectrum_size()
assert F in (551300,585200)
A=MonomialRing(Even(74))
pool=ThreadPoolExecutor(threads)
def parallel(fn,n):return list(pool.map(fn,range(n)))
ev=NS(A=A,cfg=cfg,base=G,ks_special_prime=P,evalmod_radius=802,threads=threads,parallel=parallel,schur=A.to_schur,B=NS(d=213))
eng=NS(cfg=cfg,ev=ev,A148=MonomialRing(Even(74,148)),opt=NS(profile=False,merge_scale=True))
pack=Packed(ev,use_go=True)
eng.reconstruct=pack.reconstruct;A.from_schur=pack.from_schur
co=eng.coeff=local74.Local(ev,root)
u,v=co.diag,co.entry
co.diag=np.stack([u[1],-u[0]]);co.entry=np.stack([-v[1],v[0]])
lib=c.CDLL('./batch74.so')
lib.raw74.argtypes=lib.dot74.argtypes=[word,word,arr,arr,integer,integer,arr]
lib.finish74.argtypes=[word,word,arr,arr]
bridge=bridge74.bridge(compact=True)
convert=key_batch()
def pub(keys,d,W,ps):
    assert len(ps)<=24 and all(len(k)>=d and int(k.metadata['modulus'])%W==0 for k in keys)
    return convert_keys(convert,[keydata[k.path] for k in keys],keys[0].metadata['width'],2*d*N,W,ps,parallel,threads)
def dot(x,y,ps,state):
    nt,rows,lanes,n=x.shape
    assert n==N and y.shape==(nt,rows*2*N) and x.flags.c_contiguous
    sh=len(state)
    def work(task):
        h,j=divmod(task,nt)
        a=h*rows//sh;b=(h+1)*rows//sh
        if a==b:return
        assert not lib.dot74(ps[j],A.schur.kernels[j].omega,x[j,a:],y[j,2*N*a:],b-a,lanes,state[h,j])
    parallel(work,sh*nt)
def finish(acc,ps,W,bound):
    sh,nt,lanes,_,_=acc.shape
    assert sh<=12
    res=np.empty((nt,lanes,2,N),np.uint64)
    def work(t):
        j,r=divmod(t,2*lanes);a,b=divmod(r,2)
        x=acc[:,j,a,b].sum(axis=0,dtype=np.uint64)%np.uint64(ps[j])
        assert not lib.finish74(ps[j],A.schur.kernels[j].omega,x,res[j,a,b])
    parallel(work,nt*lanes*2)
    return op.recover(res,ps,bound,W)
class Ops(Arithmetic):
    def raw(self,terms,m,pair,plain_peak=None,hold=None):
        assert not pair and hold is None
        lanes=len(terms[0][0].data)
        bound=36*64*2*N*(m//2)*(plain_peak or m//2)*len(terms)
        native=m in self.native_map and plain_peak is None
        if native:
            ps=self.native_map[m];bound=m//2
            assert math.prod(ps)==m
            self.stats['native_raw_calls']+=1
            self.stats['native_primes']+=len(ps)
        else:ps=ensure_primes(A,bound)
        x=self.linear([(1,np.stack([a.data for a,b in terms],axis=1))],12*(m//2)+1)
        self.basis(x,True)
        X=self.rns(x,ps);Y=self.rns(np.stack([b.data for a,b in terms],axis=1),ps)
        z=np.empty((len(ps),lanes,3,N),np.uint64)
        def work(t):
            j,h=divmod(t,lanes)
            assert not lib.raw74(ps[j],native_roots[ps[j]] if native else A.schur.kernels[j].omega,X[j,h],Y[j,h],len(terms),int(plain_peak is not None),z[j,h])
        parallel(work,lanes*len(ps))
        return self.recover(z,ps,bound,m)
    def switch(self,rows,K,emergency=False,join=None,unrounded=False,residue_out=False):
        assert not emergency and not join and not residue_out
        d,bound,ps=self.switch_plan(K);W=K*P
        x=self.rns(self.digits(rows,d).transpose(1,0,2,3),ps)
        y=pub([ev.sq],d,W,ps)
        acc=np.zeros((min(d,math.ceil(threads/len(ps))),len(ps),len(rows),2,F),np.uint64)
        dot(x,y,ps,acc)
        z=finish(acc,ps,W,bound)
        return z if unrounded else self.linear([(1,z)],K,before=W,den=P)
op=Ops(eng,pack,None)
plan=cfg['phase_rns'];assert plan['recipe']=='wide119'
op.M=M=list(map(int,plan['moduli']))
op.S=[mp.mpf(x) for x in plan['scales'][:-1]]+[int(plan['scales'][-1])]
cs=sorted({q**a*D**b for a in range(16) for b in range(4)})
old=[min(c for c in cs if c>=m) for m in M[:-1]];old[-1]=q**2*D**3
op.L=divisor_after_drop(cfg,M,old,24)
op.adjust=phase_rns.moves(plan);op.join_mode='reference'
import importlib,flex_graph as factor_program
graph=importlib.import_module(os.environ.get('RS_GRAPH','fitted24'))
op.factor_plan=factor_program.build(M,op.S[-1],graph.OPS,graph.DEN)
assert len(op.factor_plan[3])+getattr(graph,'DOUBLES',6)==14
assert M[-1]==q**3*D**2
keydata={}
def loadkey(name):
    k=PackedKeyRows(root/'keys'/name)
    a=np.memmap(k.path+'.bin',dtype=np.uint8,mode='r')
    _=int(a[::4096].sum())
    keydata[k.path]=a
    return k

import fused,back_project,wordchain,gc
from words import extent
assert '/next/wide/' in fused.__file__ and '/next/wide/' in back_project.__file__
op.native_map=dict(zip(M[:-1],plan['bases']))
assert len(op.native_map)==13 and all(math.prod(y)==m for m,y in op.native_map.items())
native_roots=dict(zip(plan['primes'],plan['roots']))
for p,w in native_roots.items():
    assert pow(w,150,p)==1 and all(pow(w,150//r,p)!=1 for r in [2,3,5])
eng.wordops=op;eng.unified=True;eng.flat=cfg['flat']
eng.opt=NS(profile=False,word_chain=True,word_crt=True,merge_direct=True,lift_final_front=True,
           split_pair=True,pair_style=8,front_guard=32,back_guard=32,wire_dot=True,
           tail_one=True,shared_return=True)
op.split_radix=False
eng.batch_rows=convert;eng.raw=keydata
direct=co.directlib=c.CDLL(os.getenv('RS_MATRIX_LIB','port/direct74.so'))
if hasattr(direct,'prepare48'):assert direct.prepare48()==0
direct.rs_first_direct.argtypes=[integer,integer,word,c.c_void_p,arr,arr,integer,integer]
direct.rs_accumulate_first.argtypes=[integer,word,word,arr,arr]
assert '/next/wide/' in wordchain.__file__ and G**2>Q
chainop=wordchain.Chain.__new__(wordchain.Chain)
chainop.op=op;chainop.eng=eng;chainop.N=N;chainop.ev=ev
def action(stage,x,m,drop,stat):
    return chainop.action(stage,x,m,drop,stat)
def offline(i,stats):
    from time import process_time
    worker_start=process_time()
    if i in (0,1,2) and not hasattr(eng,'composed'):
        t=now()
        eng.composed=fused.Composed(eng,True)
        comp=eng.composed
        chainop.extra=12*comp.fulltop+1
        name='forward'
    elif i>=4 and not hasattr(eng,'return_comp'):
        if not hasattr(eng,'composed'):eng.composed=NS(merge=True,style=8)
        t=now()
        comp=eng.return_comp=back_project.ProjectedReturn(eng)
        name='backward'
    else:return
    stats[name]={'elapsed_s':now()-t,'cpu_s':process_time()-worker_start,'detail':comp.stats}
    print('compiled',name,stats[name]['elapsed_s'],flush=True)
    (run/'offline.json').write_text(json.dumps(stats,indent=2))
def clear_front():
    if hasattr(eng,'composed') and hasattr(eng.composed,'weights'):
        del eng.composed.weights
        gc.collect()
def diag(name,y,m,n):
    p,peak=projections[name]
    z=op.raw([(Pair(y,0),p)],m,False,peak)
    if name=='phase':
        return np.stack([op.linear([(1,z[1,:2]),(sign,z[0,:2])],n,before=m,num=n,den=m) for sign in (1,-1)])
    return op.linear([(1,z[:,:2])],n,before=m,num=n,den=m)
projections={}
for name,h,m in [('phase',co.diag,Q//E),('entry',co.entry,M[-1]),('mask',co.project,q**3)]:
    projections[name]=(Pair(packed(np.stack([h,np.zeros_like(h)],axis=1),m),0),int(max(map(abs,h.flat))))
def chain():
    assert (root/'evk.json').exists()
    assert not (run/'cycle1-B3.pkl').exists()
    start_io=now()
    ev.ek=parallel(lambda j:loadkey('trace-%03d'%j),213)
    ev.sq=loadkey('relin')
    key_io=now()-start_io
    ensure_primes(A,1<<1790);ensure_primes(eng.A148,1<<1210)
    assert all(k.q>(1<<60)-(1<<20) for k in A.schur.kernels[:24])
    cin=load_pickle(root/'input.pkl')['cipher']
    source=packed([[cin.c0,cin.c1]],Q)
    shift=maps['F']['parameters']['skip_shifts'];bits=maps['B']['bits']
    summary=run/'summary.json'
    if not summary.exists():
        save_pickle(run/'input.pkl',dict(cipher=cin))
        stats=dict(m=74,N=N,evalmod='complex',h=128,slots=cfg["S"],layout=cfg["message_layout"],t0=cfg["t0"],log2qp=math.log2(Q*P),stages=[],mode='single bootstrap')
    else:stats=json.loads(summary.read_text())
    setups=run/'offline.json'
    off=json.loads(setups.read_text()) if setups.exists() else {}
    off['key_map_touch_s']=key_io
    print('ready, starting at',len(stats['stages']),flush=True)
    for i,label in enumerate(['F1','F2','F3','EvalMod','B1','B2','B3']):
        if i<len(stats['stages']):
            checkpoint=load_pickle(run/f'cycle1-{label}.pkl')['cipher']
            m=checkpoint[0].modulus;y=packed([[z.c0,z.c1] for z in checkpoint.values()],m)
            if i==4:entrance=np.load(run/'entry.npy')
            continue
        if i==3:clear_front()
        if i==3:
            import residues74
            started=now()
            flow=residues74.prepare()
            off['phase']={'elapsed_s':now()-started}
            setups.write_text(json.dumps(off,indent=2))
        offline(i,off)
        info={};t=now()
        if i==0:
            m=Q;y=action(0,source,Q,1,info)
        elif i==1:
            h=op.linear([(1<<shift[1],source)],Q)
            y=action(1,np.concatenate([y,h]),Q,E,info);m=Q//E
        elif i==2:
            h=op.linear([(E<<shift[2],source)],Q)
            v=op.linear([(E,y)],Q)
            y=action(2,np.concatenate([v,h]),Q,E,info)
            a=now();y=diag('phase',y,m,M[0]);m=M[0]
            info['diagonal_s']=now()-a
        elif i==3:
            y,a,times=residues74.evaluate(y,flow)
            m=M[-1]
            info.update(polynomial_s=a-t,squares_s=times,joint_flow=True)
        else:
            j=i-4
            if not j:
                a=op.linear([(1,y[1]),(-1,y[0])],m);b=op.linear([(1,y[0]),(1,y[1])],m)
                y=entrance=diag('entry',np.stack([a,b]),m,m)
                info['entry_s']=now()-t
            else:
                skip=op.linear([(1<<sum(bits[1:1+j]),entrance)],m,before=M[-1],den=M[-1]//m)
                y=np.concatenate([y,skip])
            y=action(i-1,y,m,D if j<2 else 1,info)
            if j<2:m//=D
            else:
                a=now();y=diag('mask',y,m,q*q);m=q*q
                info['mask_s']=now()-a
        secs=now()-t
        print(label,secs,info,flush=True)
        if i==4:np.save(run/'entry.npy',entrance)
        checkpoint={j:Cipher(a,b,m) for j,(a,b) in enumerate(unpacked(y))}
        save_pickle(run/f'cycle1-{label}.pkl',dict(cipher=checkpoint))
        stats['stages'].append(dict(name=label,compute_s=secs,detail=info))
        stats['compute_s']=sum(s['compute_s'] for s in stats['stages'])
        tmp=summary.with_suffix('.tmp');tmp.write_text(json.dumps(stats,indent=2));tmp.replace(summary)
if __name__=='__main__':
    sys.modules['run']=sys.modules[__name__]
    chain()

