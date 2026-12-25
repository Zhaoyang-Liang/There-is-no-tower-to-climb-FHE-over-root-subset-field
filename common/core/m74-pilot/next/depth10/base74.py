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
base=Path('next/evenfull')
root=base/'input';run=Path('next/depth10')
cfg=json.loads((root/'manifest.json').read_text())
maps=json.loads((root/'maps.json').read_text())
from keymake import Q,P,G,q,H,r,rows,width
original=cfg.copy()
cfg.update(Q=str(Q),special=str(P),base=str(G),gadget_rows=rows,base_power=211,special_bits=385)
E,E1,D=map(int,cfg['linear_weight_scales']['forward'])
N=64824;F=math.comb(150,3);threads=48
libprobe=c.CDLL('./batch74.so')
if hasattr(libprobe,"spectrum_size"):F=libprobe.spectrum_size()
assert F==551300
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
convert=None
def pub(keys,d,W,ps):
    assert len(keys)==1 and len(keys[0])>=d and int(keys[0].metadata['modulus'])%W==0
    # Use the arbitrary-length word CRT path. The old key_batch.cpp was capped at 24 primes.
    sz=2*d*N
    z=np.zeros((sz,8*(width//8+1)),np.uint8)
    z[:,:width]=keydata[keys[0].path][:sz*width].reshape(sz,width)
    return op.rns(op.linear([(1,z.view(np.uint64))],W),ps)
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
M0=list(map(int,plan['moduli']))
op.M=M=[m*H for m in M0]
op.S=[mp.mpf(x) for x in plan['scales'][:-1]]+[int(plan['scales'][-1])]
cs=sorted({q**a*D**b for a in range(16) for b in range(4)})
old=[min(c for c in cs if c>=m) for m in M0[:-1]];old[-1]=q**2*D**3
op.L=[H*k for k in divisor_after_drop(original,M0,old,24)]
op.adjust=phase_rns.moves(plan);op.join_mode='reference'
import importlib,flex_graph as factor_program
graph=importlib.import_module(os.environ.get('RS_GRAPH','fitted24'))
op.factor_plan=factor_program.build(M,op.S[-1],graph.OPS,graph.DEN)
assert len(op.factor_plan[3])+getattr(graph,'DOUBLES',6)==14
assert M[-1]==q**3*D**2*H and all(Q%k==0 for k in op.L)
keydata={}
import fused,wordchain,gc
from words import extent
assert '/next/wide/' in fused.__file__
op.native_map={}
native_roots={}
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
assert '/next/wide/' in wordchain.__file__ and G**rows>Q
ensure_primes(A,1<<2450)
assert len(A.schur.kernels)>=40
op.profile=True
