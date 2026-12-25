"""Resident, exact, public evaluator for the paper's r129 implementation.
No private file is opened. All files, plans, public norms and code are prepared
before starting the timer. Diagnostics run in a separate process after exit.
"""
import sys,os,json,math,ctypes,resource,time,copy,argparse,hashlib
from pathlib import Path
from types import SimpleNamespace
from time import perf_counter
from contextlib import contextmanager
import runtime
runtime.build()
import numpy as np
import native_crt,native,products122,rational127,weights123
from axes122 import layout_flow
from forward129 import Full,attach129,check,normlib
from engine import AxisSink
from base123 import evaluator
import run_distributed_bootstrap as runner
from kernels import ensure_primes,reconstruct
from multiply import multiply129
from kernel_adapter import preload,strided,bridge
runner.mp.mp.dps=90
STAGES='F1 F2 F3 EvalMod B1 B2 B3'.split()
COMPOSED=('fused','tensor2','tensor3')
COMPACT=('compact','wide8')+COMPOSED
SLICED=('slices','wide-reference')+COMPACT
WORDS=('words',)+SLICED
VECTORS=('vec8','cache8')+WORDS
CUBES=('cubes',)+VECTORS
PACKED=('packed',)+CUBES
TRIANGULAR=('tri',)+PACKED
VERSIONS=('grouped','shared')+TRIANGULAR

def stamp():
    r=resource.getrusage(resource.RUSAGE_SELF)
    return (perf_counter(),r.ru_utime+r.ru_stime,r.ru_majflt,r.ru_inblock,r.ru_oublock,r.ru_maxrss)
def delta(a,b):
    t={k:y-x for k,x,y in zip(('wall_s','cpu_s','major_faults','in_blocks','out_blocks'),a,b)}
    t['peak_process_rss_kib']=b[5]
    return t
def groups(stage,n):
    if stage==2:return [(j,j+1) for j in range(n)]
    if stage==1 and n==8:return [(0,2),(2,4),(4,6),(6,7),(7,8)]
    return [(j,min(j+2,n)) for j in range(0,n,2)]

class Resident:
    def __init__(self,root,opt):
        self.opt=opt
        stats={};t=stamp()
        self.ev=ev=evaluator(root,opt.threads)
        self.cfg=copy.deepcopy(ev.cfg)
        self.cfg3=copy.deepcopy(ev.cfg)
        self.cfg3['linear_weight_scales']['backward'][2]=self.cfg['q']
        self.newton=self.cfg.get('layout')=='newton-v1'
        if self.newton:
            self.flow=[('forward',0,1,2),('forward',1,3,2),('forward',2,3,2),('evalmod',0,2,2),
                       ('backward',0,2,2),('backward',1,4,2),('backward',2,4,1)]
        else:self.flow=layout_flow(self.cfg)
        self.op=op=Full(ev);attach129(op)
        self.sm=np.ascontiguousarray(np.asarray(ev.src).T,dtype=np.int64)
        check(self.sm.shape==(ev.A.n,6) and self.sm.min()>=0 and self.sm.max()<=ev.A.n,'basis')
        self.native=preload()
        self.spectral=strided(opt.profile)
        from kernel_adapter import vector_rows
        self.vectors={v:vector_rows(opt.profile,v!='vec8') for v in opt.variants if v in VECTORS}
        self.bridge=[ev.bridge,bridge(True)]
        self.flat=self.cfg.get('flat')
        self.back_matrix=self.cfg.get('coefficient_return')
        self.late_diagonal=getattr(opt,'late_diagonal',False)
        if self.late_diagonal:check(self.flat and set(opt.variants)<=set(WORDS),'delayed diagonal requires words')
        if self.back_matrix:check(self.flat and set(opt.variants)<=set(WORDS),'return kernel needs word arithmetic')
        if getattr(opt,'schedule','base')!='base':
            check(set(opt.variants)<=set(WORDS),'alternative schedule needs word evaluator')
        elif self.flat and self.flat.get('guard',0):
            check(opt.until in ('F1','F2','F3'),'guarded entry must use a matched scale plan')
        self.unified=self.flat and self.flat.get('unified',False)
        if self.unified:check(opt.variants==['tensor3'] and self.late_diagonal,'unified matrices require composed linear evaluation')
        if self.flat:
            drop=self.flat['drop']
            self.low_bridge=[bridge(False,drop) if set(opt.variants)&{'grouped','shared'} else None,bridge(True,drop)]
        if set(opt.variants).intersection(COMPACT):
            from kernel_adapter import key_batch
            self.batch_rows=key_batch()
            self.narrow=bridge(True,compact=True)
            if self.flat:self.narrow_pre=bridge(True,drop,compact=True)
        if set(opt.variants).intersection(('wide8','wide-reference')):
            check(self.flat,'extended last digit is for flat F2 only')
            self.last={v:bridge(True,compact=v=='wide8',wide=True) for v in opt.variants if v in ('wide8','wide-reference')}
        op.load=self.load
        dlib=products122.dot122()
        products122.dot122=lambda:dlib
        import phase
        if opt.evalmod=='complex':
            check(self.flat and self.back_matrix and set(opt.variants)<=set(WORDS),'complex phase uses both coefficient endpoints')
        self.evaluate=phase.evaluator('paired' if opt.evalmod=='complex' else opt.evalmod,opt.profile,opt.baby)
        if not opt.until or opt.until not in ('F1','F2','F3'):
            rational127.coefficients(ev.evalmod_radius,self.cfg['r'],127,runner.mp.mp.prec)
        normlib()
        native_crt.library()
        ensure_primes(ev.A,1<<2010)
        stats['evaluator_and_build']=delta(t,stamp())
        self.raw={}
        t=stamp()
        map_rows=getattr(opt,'map_rows',False)
        if map_rows:check(opt.word_chain and self.unified and opt.compose_back,'mapped keys require full composition')
        mapped=[]
        for key in ev.ek+([] if opt.until in ('F1','F2','F3') else [ev.sq]):
            h=key.metadata
            path=Path(key.path).with_suffix('.bin')
            size=2*ev.A.n*h['width']*len(key)
            check(h['byteorder']=='little' and h['n']==ev.A.n and path.stat().st_size==size,'key')
            if map_rows and key.path!=ev.sq.path:
                # All sixteen balanced public rows are used.
                # Read-only file-backed storage avoids a second copy.
                check(len(key)>=16,'key rows')
                size=16*2*ev.A.n*h['width']
                self.raw[key.path]=np.memmap(path,dtype=np.uint8,mode='r',shape=(size,))
                mapped.append(key.path)
            else:self.raw[key.path]=np.fromfile(path,dtype=np.uint8)
            check(self.raw[key.path].size==size,'key length')
        if mapped:
            step=os.sysconf('SC_PAGE_SIZE')
            def touch(i):
                a=self.raw[mapped[i]]
                # Touch one byte per page, including the last partial page.
                np.bitwise_or.reduce(a[::step])
            ev.parallel(touch,len(mapped))
            stats['mapped_directions']=len(mapped)
        stats['key_read']=delta(t,stamp())
        stats['key_bytes']=sum(v.nbytes for v in self.raw.values())
        self.meta={};self.weights={}
        self.coeff=None
        if self.cfg.get('compound_front'):
            from compound_eval import Local
            t=stamp();self.coeff=Local(ev,root)
            if opt.evalmod=='complex':
                # J=i on the head and -i on the partner. F3 output is J*x,
                # B0 first applies -J. Fold both into already encoded weights.
                u=self.coeff.diag;v=self.coeff.entry
                self.coeff.diag=np.stack([u[1],-u[0]])
                self.coeff.entry=np.stack([-v[1],v[0]])
            stats['coefficient_setup']=delta(t,stamp())
            stats['coefficient_bytes']=self.coeff.memory()
        t=stamp()
        base=root/'standard' if self.coeff else root
        checked=(base/'weights-checked.json').is_file()
        for dr,i,ni,no in self.flow[:(STAGES.index(opt.until)+1 if opt.until else 7)]:
            if dr=='evalmod':continue
            entries=self.cfg['stages'][dr][i]
            for e in entries:
                name=e['name']
                folder=root if not self.coeff or dr=='forward' and i==2 and e['input']<2 else base
                path=folder/'weights'/name
                meta=json.loads(path.with_suffix('.json').read_text())
                src=meta.get('alias_of')
                sign=int(meta.get('alias_multiplier',1))
                if not (i==1 and checked and src in {v['name'] for v in entries} and sign in [-1,1]):
                    src,sign=name,1
                self.meta[name]=(src,sign)
                if src==name:
                    self.weights[name]={k:np.load(str(path)+'-'+k+'.npy',allow_pickle=False) for k in weights123.array_parts(meta)}
        stats['public_weights_read']=delta(t,stamp())
        stats['public_weight_bytes']=sum(a.nbytes for w in self.weights.values() for a in w.values())
        self.norms={};names=list(self.weights)
        N=ev.A.n;t=stamp()
        def one(i):
            name=names[i];w=self.weights[name]
            def norm(label,rows):
                x=w[label];y=w.get(label+'-high',x)
                check(all(v.dtype==np.int64 and v.flags.c_contiguous and v.shape==x.shape for v in (x,y)) and x.size==rows*N and x.shape[-1]==N,'weight')
                z=np.zeros(2,np.uint64)
                rc=normlib().norm124(N,rows,self.sm.ctypes.data,x.ctypes.data,y.ctypes.data,int(x is not y),z.ctypes.data)
                check(not rc,'public norm')
                return int(z[0])+(int(z[1])<<64)
            self.norms[name]=norm('v',1),norm('w',ev.B.d)
        ev.parallel(one,len(names))
        stats['public_norms']=delta(t,stamp())
        stats.update(threads=ev.threads,requested_threads=opt.threads,affinity=sorted(os.sched_getaffinity(0)),m=ev.A.m)
        self.base=(ev.A.from_schur,ev.fast,ev.cache.lib,ev.batch_lib,dlib,reconstruct)
        self.optimized={}
        if set(opt.variants).intersection(PACKED):
            import products_fast,kernel_adapter
            t=stamp()
            pack=products_fast.Packed(ev,use_go=getattr(opt,'word_crt',False))
            self.optimized['packed']=(pack.from_schur,ev.fast,ev.cache.lib,ev.batch_lib,dlib,pack.reconstruct)
            if set(CUBES).intersection(opt.variants):
                lib=kernel_adapter.cube_products()
                self.optimized['cubes']=(pack.from_schur,lib,lib,lib,lib,pack.reconstruct)
                if set(WORDS).intersection(opt.variants):
                    import words
                    self.wordops=words.Arithmetic(self,pack,lib)
                    if opt.until not in ('F1','F2','F3'):self.wordops.prepare(opt.evalmod,opt.baby)
                if set(SLICED).intersection(opt.variants):self.slicer=kernel_adapter.slices()
                for v in VECTORS:self.optimized[v]=self.optimized['cubes']
            stats['additional_plans']=delta(t,stamp())
        if set(opt.variants).intersection(COMPOSED):
            check(self.flat and 'main_factors' in self.flat,'shared grids required for precomposition')
            from fused import Composed
            self.coeff.enable_direct()
            t=stamp()
            extra='tensor3' in opt.variants
            if extra:check(set(opt.variants)=={'tensor3'},'single precomposition type')
            self.composed=Composed(self,include_skip=extra)
            stats['composed_setup']=delta(t,stamp())
            stats['composed']=self.composed.stats
        self.return_comp=None
        if getattr(opt,'compose_back',False):
            check(self.back_matrix and opt.variants==['tensor3'],'backward composition expects tensor3')
            from fused_return import Return
            # Only the first two rows of each direction remain necessary.
            # The source files, square key and all material on disk are intact.
            def keep(count):
                for key in ev.ek:
                    if key.path!=ev.sq.path:
                        n=count*2*ev.A.n*key.metadata['width']
                        self.raw[key.path]=self.raw[key.path][:n].copy()
            t=stamp()
            if not map_rows:keep(2)
            if getattr(opt,'back_guard',0):
                from back_project import ProjectedReturn
                self.return_comp=ProjectedReturn(self)
            else:self.return_comp=Return(self)
            if self.unified:
                for key in ev.ek:
                    if key.path!=ev.sq.path:del self.raw[key.path]
                check(set(self.raw)=={ev.sq.path},'square key stays resident')
            else:keep(1)
            stats['return_setup']=delta(t,stamp())
            stats['return_composed']=self.return_comp.stats
            stats['key_bytes_kept']=sum(v.nbytes for v in self.raw.values())
        if getattr(opt,'store_first',False):
            check(self.return_comp and self.unified,'prestore after key release')
            t=stamp()
            stats['stored_first']=self.composed.promote()
            stats['promote_setup']=delta(t,stamp())
        if getattr(opt,'spectra',False) or getattr(opt,'bitlane',False):
            check(set(opt.variants)<=set(WORDS),'spectra need word evaluator')
            from spectra import Split
            t=stamp()
            self.wordops.split=Split(self.wordops,bitlane=getattr(opt,'bitlane',False),workspace=getattr(opt,'spectrum_work',0) or None)
            work=self.wordops.split.workspace
            stats['spectrum_workspace_bytes']=0 if work is None else work.nbytes
            stats['spectrum_bytes']=self.wordops.split.norm.nbytes
            if self.cfg.get('phase_rns') and not opt.expanded_product:
                self.wordops.native_split=Split(self.wordops,bitlane=opt.bitlane,native=self.cfg['phase_rns'],workspace=work)
                stats['spectrum_bytes']+=self.wordops.native_split.norm.nbytes
            stats['spectrum_setup']=delta(t,stamp())
        self.prepare_square=getattr(opt,'prepare_square',False)
        if self.prepare_square:
            check(set(opt.variants)<=set(WORDS) and opt.until not in ('F1','F2','F3'),'square preparation requires a word circuit')
            t=stamp()
            stats['square']=self.wordops.prepare_spectra(middle=opt.cycles==2 and not opt.until)
            from batch64 import Bank
            assert opt.phase_flow and opt.batch_phase and opt.coadd and opt.short_cube
            bank=self.wordops.bank=Bank(self.wordops)
            stats['batch64']=dict(threads=bank.workers,hold_bytes=bank.hold.nbytes,points=bank.sp.f)
            stats['square_setup']=delta(t,stamp())
        self.chain=None
        if getattr(opt,'word_chain',False):
            from wordchain import Chain
            t=stamp();self.chain=Chain(self,root);stats['word_chain_prepare']=delta(t,stamp())
        self.stats=stats
    def select(self,variant):
        import relin122
        ev=self.ev
        ev.A.from_schur,ev.fast,ev.cache.lib,ev.batch_lib,dlib,self.reconstruct=self.optimized.get(variant,self.base)
        products122.reconstruct=relin122.reconstruct=self.reconstruct
        products122.dot122=lambda:dlib
        ev.bridge=self.bridge[int(variant in TRIANGULAR)]
        self.vector_rows=self.vectors.get(variant)
        self.split_trace=variant in SLICED
        self.packed_eval=variant in WORDS
        self.compact=variant in COMPACT
        self.wide=getattr(self,'last',{}).get(variant)
    def load(self,key,rows,work,ps,parallel):
        h=key.metadata
        check(0<rows<=len(key) and int(h['modulus'])%work==0,'key domain')
        n=rows*2*h['n']*h['width']
        return native.convert(self.op.nat,self.raw[key.path][:n],h['width'],work,ps,parallel,workers=min(2*h['n'],self.ev.threads))
    def fill_weight(self,name,kind,ps,out,k,first,last):
        w=self.weights[name]
        lo=w[kind];hi=w.get(kind+'-high',lo)
        n=self.ev.A.n
        rc=self.native.weight_stripe(n,lo.size//n,self.sm.ctypes.data,lo.ctypes.data,hi.ctypes.data,int(hi is not lo),
                  len(ps),ps.ctypes.data,out[0,k].ctypes.data,out.strides[0]//8,first,last)
        check(not rc,'weight conversion')
    def plan(self,stage,inputs,blocks,stat):
        ev=self.ev;A=ev.A
        dr,i,ni,no=self.flow[stage]
        check(sorted(inputs)==list(range(ni)),'input count')
        M=inputs[0].modulus
        check(all(c.modulus==M for c in inputs.values()),'mixed moduli')
        pairs=[(inputs[h].c0,inputs[h].c1) for h in range(ni)]
        mx=[max(abs(int(v)) for r in x for v in r) for x in pairs]
        size=[max(sum(abs(int(v)) for v in r) for r in x) for x in pairs]
        plans=[];dbound=bound=0
        for lo,hi in blocks:
            names=[];edges=[];v=[];w=[];row=[0]*(hi-lo);direct=[0]*(hi-lo)
            for e in self.cfg['stages'][dr][i]:
                if not lo<=e['output']<hi:continue
                h,o=e['input'],e['output']-lo
                src,sign=self.meta[e['name']]
                if src not in names:
                    names.append(src);vn,wn=self.norms[src];v.append(vn);w.append(wn)
                k=names.index(src)
                row[o]+=w[k]*size[h];direct[o]+=v[k]*mx[h]
                edges.append((k,h,o,sign))
            check(max(row)>0,'empty trace')
            dbound=max(dbound,384*max(direct))
            bound=max(bound,dbound,ev.trace_bound(row,w,edges,pairs))
            plans.append(SimpleNamespace(lo=lo,hi=hi,names=names,edges=np.asarray(sorted(edges),np.int32)))
        ps=ensure_primes(A,bound)
        stat.update(trace_primes=len(ps),weight_blocks=sum(len(a.names) for a in plans),outputs=no)
        return plans,pairs,M,ps,bound,dbound
    def trace(self,stage,inputs,blocks,stat):
        ev=self.ev;A=ev.A;N=A.n;d=ev.B.d
        t=perf_counter()
        plans,pairs,M,ps,bound,dbound=self.plan(stage,inputs,blocks,stat)
        nt=len(ps);no=blocks[-1][1];pv=np.asarray(ps,np.uint64)
        ev.layer_id=self.flow[stage][:2]
        self.op.plan.begin(inputs)
        try:cc,keep=ev.inputs122.prepare(pairs,ps)
        finally:self.op.plan.end()
        moments=np.empty((nt,no,d+1,N),np.uint64)
        dr=np.empty((nt,no,2,N),np.uint64)
        stat['trace_prepare_s']=perf_counter()-t
        public=kernel=0.
        # Each output pair and prime has its own destination. Limit the working
        # set by grouping independent pairs, never by discarding a CRT factor.
        batch=[]
        def apply(batch):
            nonlocal public,kernel
            t=perf_counter();jobs=[]
            for g in batch:
                g.W=np.empty((nt,len(g.names),d*N),np.uint64)
                g.D=np.empty((nt,len(g.names),N),np.uint64)
                for k,name in enumerate(g.names):
                    jobs.append((name,'v',pv,g.D,k,0,1))
                    for r in range(0,d,24):jobs.append((name,'w',pv,g.W,k,r,min(d,r+24)))
            ev.parallel(lambda j:self.fill_weight(*jobs[j]),len(jobs))
            public+=perf_counter()-t
            t=perf_counter()
            def run(j):
                g=batch[j//nt];j%=nt;p=ps[j]
                rc=ev.joint_lib.joint_layer(A.m,p,A.schur.kernels[j].omega,g.W[j],len(g.names),0,
                   cc[j],len(pairs),g.hi-g.lo,g.edges,len(g.edges),moments[j,g.lo:g.hi],g.D[j],len(g.names),
                   g.edges,len(g.edges),ev.ks_special_prime%p,dr[j,g.lo:g.hi],0,1)
                check(not rc,'joint trace')
            if not self.split_trace:ev.parallel(run,nt*len(batch))
            else:
                shards=min(A.m-2,max(2,math.ceil(ev.threads/(nt*len(batch)))))
                lanes=[]
                for g in batch:
                    g.rows=np.empty((nt,2*(g.hi-g.lo),A.m-2,A.m*(A.m-1)//2,A.m),np.uint64)
                    lanes.extend((g,k) for k in range(2*(g.hi-g.lo)))
                def part(job):
                    j,h=divmod(job,shards)
                    g=batch[j//nt];j%=nt;p=ps[j]
                    lo=2+(A.m-2)*h//shards;hi=2+(A.m-2)*(h+1)//shards
                    rc=self.slicer.joint_layer(A.m,p,A.schur.kernels[j].omega,g.W[j],len(g.names),0,
                      cc[j],len(pairs),g.hi-g.lo,g.edges,len(g.edges),g.rows[j],g.D[j],len(g.names),
                      g.edges,len(g.edges),ev.ks_special_prime%p,dr[j,g.lo:g.hi],0,lo,hi)
                    check(not rc,'split trace')
                ev.parallel(part,nt*len(batch)*shards)
                tmid=perf_counter()
                def collect(job):
                    h,j=divmod(job,nt);g,k=lanes[h]
                    o,r=divmod(k,2)
                    rc=self.slicer.rs_collect(A.m,ps[j],A.schur.kernels[j].omega,g.rows[j,k],moments[j,g.lo+o,r:],1-r)
                    check(not rc,'recover high slices')
                ev.parallel(collect,len(lanes)*nt)
                stat.setdefault('slice_batches',[]).append(dict(shards=shards,outputs=len(lanes)//2,
                  scratch=sum(g.rows.nbytes for g in batch),rows_s=tmid-t,recover_s=perf_counter()-tmid))
                for g in batch:del g.rows
            kernel+=perf_counter()-t
            for g in batch:del g.W,g.D
        used=0
        for g in plans:
            size=nt*len(g.names)*(d+1)*N*8
            if self.split_trace:size+=nt*2*(g.hi-g.lo)*(A.m-2)*(A.m*(A.m-1)//2)*A.m*8
            if batch and used+size>(self.opt.weights_gib<<30):
                apply(batch);batch=[];used=0
            batch.append(g);used+=size
        if batch:apply(batch)
        t=perf_counter()
        z=np.zeros((no,2,N),dtype=object)
        if dbound:z+=A.from_schur(self.reconstruct(dr.reshape(nt,-1),ps,dbound,M).reshape(2*no,N)).reshape(no,2,N)
        z[:,0]+=A.from_schur(self.reconstruct(moments[:,:,0,:].reshape(nt,-1),ps,bound,M).reshape(no,N))
        stat.update(trace_public_s=public,trace_kernel_s=kernel,trace_reconstruct_s=perf_counter()-t)
        return SimpleNamespace(moments=moments,M=M,z=z,ps=ps,bound=bound)

    def public(self,keys,L,work,pv):
        ev=self.ev
        size=2*L*ev.A.n;count=len(keys)
        # Native converter writes each consecutive prime with stride n. A
        # single flat buffer avoids a second concatenation of multi-GiB keys.
        w=keys[0].metadata['width']
        if self.compact:
            from kernel_adapter import convert_keys
            check(all(len(k)>=L and k.metadata['width']==w and int(k.metadata['modulus'])%work==0 for k in keys),'compact key shape')
            return convert_keys(self.batch_rows,[self.raw[k.path] for k in keys],w,size,work,pv,ev.parallel,ev.threads)
        raw=np.empty((count,size*w),np.uint8)
        def cp(j):
            key=keys[j];h=key.metadata
            check(len(key)>=L and h['width']==w and int(h['modulus'])%work==0,'key level')
            raw[j]=self.raw[key.path][:size*w]
        ev.parallel(cp,count)
        return native.convert(self.op.nat,raw,w,work,pv,ev.parallel,workers=min(count*size,ev.threads))
    def finish(self,sink,extra=None):
        ev=self.ev;A=ev.A
        check(sink.seen==set(range(ev.B.d)),'missing direction')
        result=np.empty((len(sink.primes),sink.outputs*2*A.n),dtype=np.uint64)
        def run(j):
            rc=ev.batch_lib.switch_finish(A.m,sink.primes[j],A.schur.kernels[j].omega,sink.state[j],sink.outputs,result[j])
            check(not rc,'inverse transform')
        ev.parallel(run,len(sink.primes))
        z=self.reconstruct(result,sink.primes,sink.bound,sink.work).reshape(2*sink.outputs,A.n)
        z=A.normalize(A.from_schur(z),sink.work)
        if extra is not None:
            z=A.normalize(z+extra.reshape(2*sink.outputs,A.n),sink.work)
        P=ev.ks_special_prime
        if P!=1:z=A.normalize((2*z+P)//(2*P),sink.M)
        return z.reshape(sink.outputs,2,A.n)
    def switch(self,g,scale,blocks,stat,pre=False):
        ev=self.ev;A=ev.A;no=len(g.z);M=g.M
        if getattr(g,'complete',False):
            t=perf_counter();P=ev.ks_special_prime
            extra=A.normalize(g.extra,M*P)
            z=A.normalize(g.z+(2*extra+P)//(2*P),M)
            result={j:ev.rescale(runner.Cipher(x,y,M),scale) for j,(x,y) in enumerate(z)}
            stat.update(finish_s=perf_counter()-t,fully_composed=True)
            return result
        order=[a*(A.m-3)+b for b in range(A.m-3) for a in range(3)]
        bound=g.bound
        impl=ev.bridge
        if pre:
            check(self.flat and scale==1 and max(bound,g.direct_bound)<=M//2,'pre-round bound')
            drop=self.flat['drop'];r=1<<(drop-1)
            bound=(bound+r)>>drop
            impl=self.low_bridge[int(ev.bridge is self.bridge[1])]
            check(max(map(abs,g.z.flat))<=g.direct_bound,'direct lift')
            g.z=(g.z+r)>>drop
            stat.update(pre_round_bits=drop,pre_round_bound_bits=bound.bit_length())
        if self.compact:impl=self.narrow_pre if pre else self.narrow
        sink=AxisSink(ev,M,no,bound)
        if self.wide and not pre and M==int(self.cfg['Q']):
            check(self.flat and sink.digits==9,'last quotient')
            d=8
            r=ev.base**(d-1)
            peak=(M//2+r//2)//r
            check(peak.bit_length()<=136 and peak>ev.base//2,'last word')
            impl=self.wide
            sink.bound=384*A.n*6*((d-1)*(ev.base//2)+peak)*(sink.work//2)*ev.B.d
            sink.digits=d
            sink.primes=ensure_primes(A,sink.bound)
            if len(sink.primes)!=len(sink.state):
                sink.state=np.zeros((len(sink.primes),)+sink.state.shape[1:],np.uint64)
            stat.update(wide_peak_bits=peak.bit_length(),wide_last=True)
        stat['compact']=self.compact
        pv=np.asarray(sink.primes,np.uint64);ips=np.asarray(g.ps,np.uint64)
        nt=len(pv);L=sink.digits
        args=[str(int(x)).encode() for x in (M,ev.base,g.bound)]
        width=self.opt.tile
        shards=self.opt.shards or max(1,ev.threads//nt)
        shards=min(shards,width*L)
        aux=np.zeros((shards-1,)+sink.state.shape,np.uint64)
        states=[sink.state]+list(aux)
        stat.update(switch_primes=nt,digits=L,shards=shards,batch_directions=width,output_groups=blocks,
                    key_transforms=2*L*nt*len(order)*len(blocks),digit_transforms=no*L*nt*len(order))
        d_s=p_s=s_s=0.
        times=np.zeros((shards,nt,len(native.fields)+1),np.float64)
        for first in range(0,len(order),width):
            ids=order[first:first+width];count=len(ids)
            t=perf_counter();R=count*L
            buf=np.empty((nt,R,no,A.n),np.uint64)
            def digit(k):
                rc=impl.to_digits_block(A.m,g.moments,no,g.moments.shape[2],first+1,count,
                       ips,len(ips),pv,nt,L,*args,buf,k,k+1)
                check(not rc,'decompose '+str(rc))
            ev.parallel(digit,count*no)
            t1=perf_counter()
            pub=self.public([ev.ek[key] for key in ids],L,sink.work,pv)
            t2=perf_counter()
            def run(task):
                h,j=divmod(task,nt)
                r0=h*R//shards;r1=(h+1)*R//shards
                if r0==r1:return
                for lo,hi in blocks:
                    fn=self.vector_rows if self.vector_rows and r1-r0>=5 else self.spectral.cube_rows
                    rc=fn(A.m,sink.primes[j],A.schur.kernels[j].omega,
                        pub[j,2*A.n*r0:],buf[j,r0,lo],r1-r0,hi-lo,states[h][j,lo:hi],times[h,j],4,no)
                    check(not rc,'spectral')
            ev.parallel(run,nt*shards)
            t3=perf_counter()
            d_s+=t1-t;p_s+=t2-t1;s_s+=t3-t2
            sink.seen.update(ids)
            del pub,buf
        t=perf_counter()
        if shards>1:
            def merge(j):
                rc=self.native.merge_stripe(sink.state[j],aux[0,j],aux.strides[0]//8,sink.state[j].size,shards-1,sink.primes[j])
                check(not rc,'merge')
            ev.parallel(merge,nt)
        t1=perf_counter()
        z=A.normalize(g.z+self.finish(sink,getattr(g,'extra',None)),M)
        result={j:ev.rescale(runner.Cipher(x,y,M),scale) for j,(x,y) in enumerate(z)}
        stat.update(digits_s=d_s,public_s=p_s,spectral_s=s_s,merge_s=t1-t,finish_s=perf_counter()-t1)
        if self.opt.profile:
            stat['kernel_thread_s']=dict(zip(native.fields,times.sum(axis=(0,1))))
            stat['vector_skipped_zero_rows']=int(times[:,:,7].sum())
        return result
    def bypass(self,stage,v,src):
        # All paths use the very same public inputs. No decryptions or new keys.
        M=v[0].modulus;ev=self.ev
        dr,i,ni,no=self.flow[stage]
        check(ni==len(v)+len(src) and len(v)==2,'skip layout')
        out=dict(v)
        for j,x in src.items():
            div,rem=divmod(x.modulus,M)
            check(not rem and (div>1 or (self.flat and stage==1 and div==1)),'skip modulus')
            if dr=='forward':
                factor=1<<self.flat['skip_shifts'][i] if self.unified else 1
                y=runner.Cipher(ev.A.normalize(x.c0*factor,M),ev.A.normalize(x.c1*factor,M),M)
            else:
                if self.back_matrix:
                    r=1<<sum(self.back_matrix['bits'][1:1+i])
                else:r=(div+(1<<(12*i-1)))>>(12*i)
                y=ev.rescale(ev.scalar(x,r),div)
            check(y.modulus==M,'skip target')
            out[j+2]=y
        return out
    def layer(self,stage,v,variant,stats):
        ev=self.ev;dr,i,ni,no=self.flow[stage]
        ev.cfg=self.cfg3 if stage==6 else self.cfg
        if stage==3:
            if self.packed_eval:v,info=self.wordops.evaluate(v,self.opt.evalmod,self.opt.baby)
            else:v,info=self.evaluate(self.op,self.cfg,v,'carry')
            stats.update(info)
            return v
        blocks=groups(stage,no)
        t=perf_counter()
        if self.back_matrix and stage>=4:
            if stage==4:
                t0=perf_counter()
                inputs={0:ev.add(v[1],ev.scalar(v[0],-1)),1:ev.add(v[0],v[1])}
                v=self.wordops.public_diagonal(inputs,self.coeff.entry,1,stats,'return_entry')
                self.back_origin=v
                stats['input_and_diagonal_s']=perf_counter()-t0
            if self.return_comp:
                z=self.coeff.main_direct(self,stage-1,v,stats,all_inputs=True)
                g=SimpleNamespace(z=z,M=v[0].modulus,complete=True)
                g.extra=self.return_comp.terms(v,g.M,stage-1,stats)
            else:g=self.coeff.trace(self,stage-1,v,stats)
        elif variant in COMPOSED and (stage in (1,2) or (self.unified and stage==0)):
            if variant=='tensor3':
                z=self.coeff.main_direct(self,stage,v,stats,all_inputs=True)
                g=SimpleNamespace(z=z,M=v[0].modulus,complete=True)
            elif variant=='fused':g=self.coeff.trace(self,stage,v,stats,bypass_only=True)
            else:
                g=self.coeff.trace(self,stage,v,stats,tail=True)
                g.z+=self.coeff.main_direct(self,stage,v,stats)
            stats['skip_trace_s']=perf_counter()-t
            g.extra=self.composed.terms(v,g.M,stage,stats)
        elif self.coeff and stage<len(self.coeff.tables):g=self.coeff.trace(self,stage,v,stats)
        else:g=self.trace(stage,v,blocks,stats)
        stats['trace_s']=perf_counter()-t
        scale=runner.weight_scale(ev.cfg,dr,i)
        if self.flat and stage<3:scale=1 if not stage else runner.weight_scale(ev.cfg,dr,i-1)
        final=bool(self.back_matrix and stage==6)
        defer=bool(self.late_diagonal and stage==2)
        out=self.switch(g,1 if (final or defer) else scale,blocks if variant=='grouped' else [(0,no)],stats,pre=bool(self.flat and not stage and not self.unified))
        if final:
            out=self.wordops.public_diagonal(out,self.coeff.project,scale,stats,'project_slots')
            self.back_origin=None
        if self.flat and stage==2:
            if getattr(self.opt,'front_detail',False):self.pre_diagonal=out
            del g
            D=runner.weight_scale(ev.cfg,dr,i)
            if defer:
                D*=scale
                stats['deferred_divisor_bits']=int(D).bit_length()
            if self.packed_eval:out=self.wordops.boundary(out,self.coeff.diag,D,stats)
            else:out=self.coeff.boundary(self,out,D,stats)
        return out
    def run(self,c,variant,cycles,until):
        # Retain only outputs and separately requested checkpoints by reference.
        # No serialization or checksums until every online timer has stopped.
        if self.chain:return self.chain.run(c,stamp,delta,STAGES)
        store={'input':c};stats=[]
        for cycle in range(1,cycles+1):
            start=stamp()
            v={0:runner.Cipher(c.c0.copy(),c.c1.copy(),int(self.cfg['Q']))}
            for stage,label in enumerate(STAGES):
                info={};t=stamp()
                if self.newton:
                    if stage in (0,4):origin=v
                    elif stage!=3:
                        v=self.bypass(stage,v,self.back_origin if self.back_matrix and stage>=5 else origin)
                        info['skip_s']=perf_counter()-t[0]
                v=self.layer(stage,v,variant,info)
                end=stamp()
                stats.append(dict(cycle=cycle,stage=label,measure=delta(t,end),detail=info))
                if stage==2 and self.flat and getattr(self.opt,'front_detail',False):
                    store[f'cycle{cycle}-F3pre']=self.pre_diagonal;self.pre_diagonal=None
                if self.opt.checkpoints or label==until:store[f'cycle{cycle}-{label}']=v
                if label==until:return store,stats
            stats.append(dict(cycle=cycle,stage='bootstrap',measure=delta(start,end)))
            c=v[0];check(c.modulus==int(self.cfg['q'])**2,'output level')
            store[f'bootstrap-{cycle}']=c
            if cycle<cycles:
                self.ev.cfg=self.cfg
                t=stamp()
                c=self.wordops.middle(c) if self.prepare_square else multiply129(self.op,self.cfg,c)
                end=stamp()
                stats.append(dict(cycle=cycle,stage='square-add',measure=delta(t,end)))
                check(c.modulus==int(self.cfg['q']),'square-add')
                store['square-add']=c
        return store,stats

def digest(row):
    h=hashlib.sha256()
    for k,x in sorted((row if isinstance(row,dict) else {0:row}).items()):
        w=(int(x.modulus).bit_length()+8)//8
        h.update((str(k)+'/'+str(x.modulus)+'\n').encode())
        for r in (x.c0,x.c1):h.update(b''.join(int(y).to_bytes(w,'little',signed=True) for y in r))
    return h.hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('bundle',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--variants',nargs='+',choices=VERSIONS,default=['shared'])
    p.add_argument('--evalmod',choices=['paired','cosine','complex'],default='paired')
    p.add_argument('--baby',type=int,choices=(4,6,8,10,12,14,16),default=8)
    p.add_argument('--schedule',choices=['base','adaptive','short','trim119','flex119','trim111','cos207','extra','tree119','tree127','tree71','rise119','wide119'],default='base')
    p.add_argument('--cycles',type=int,choices=(1,2),default=2)
    p.add_argument('--until',choices=STAGES)
    p.add_argument('--late-diagonal',action='store_true')
    p.add_argument('--front-detail',action='store_true')
    p.add_argument('--prepare-square',action='store_true')
    p.add_argument('--compose-back',action='store_true')
    p.add_argument('--spectra',action='store_true')
    p.add_argument('--bitlane',action='store_true')
    p.add_argument('--word-chain',action='store_true')
    p.add_argument('--word-crt',action='store_true')
    p.add_argument('--merge-direct',action='store_true')
    p.add_argument('--split-pair',action='store_true')
    p.add_argument('--pair-style',type=int,choices=(0,1,2,3,4,5,6,7,8,9),default=0)
    p.add_argument('--profile',action='store_true');p.add_argument('--checkpoints',action='store_true')
    p.add_argument('--expanded-product',action='store_true',help='independent expanded CRT control for a native plan')
    p.add_argument('--project-relin',type=int,default=0)
    p.add_argument('--expanded-relin',action='store_true')
    p.add_argument('--tail-one',action='store_true')
    p.add_argument('--map-rows',action='store_true')
    p.add_argument('--reuse-moves',action='store_true')
    p.add_argument('--merge-scale',action='store_true')
    p.add_argument('--key-headroom',type=int,default=0)
    p.add_argument('--even-square',action='store_true')
    p.add_argument('--joint',choices=['none','reference','spectral'],default='none')
    p.add_argument('--joint-guard',type=int,default=32)
    p.add_argument('--phase-flow',action='store_true')
    p.add_argument('--axis-diagonal',action='store_true')
    p.add_argument('--fp-axis',action='store_true')
    p.add_argument('--direct-leaf',action='store_true')
    p.add_argument('--level-basis',action='store_true')
    p.add_argument('--twice-basis',action='store_true')
    p.add_argument('--batch-phase',action='store_true')
    p.add_argument('--fit24',action='store_true')
    p.add_argument('--shared-return',action='store_true')
    p.add_argument('--coadd',action='store_true')
    p.add_argument('--short-cube',action='store_true')
    p.add_argument('--merge-low',action='store_true')
    p.add_argument('--coset-order',action='store_true')
    p.add_argument('--tail-digits',action='store_true')
    p.add_argument('--split-radix',action='store_true')
    p.add_argument('--light-aux',action='store_true')
    p.add_argument('--tilt',choices=['none','p','q','r'],default='none')
    p.add_argument('--resident-code',action='store_true')
    p.add_argument('--front-guard',type=int,default=0)
    p.add_argument('--lift-final-front',action='store_true')
    p.add_argument('--store-first',action='store_true')
    p.add_argument('--back-guard',type=int,default=0)
    p.add_argument('--wire-dot',action='store_true')
    p.add_argument('--spectrum-work',type=int,default=0)
    p.add_argument('--threads',type=int,default=48);p.add_argument('--tile',type=int,default=12)
    p.add_argument('--weights-gib',type=int,default=56);p.add_argument('--shards',type=int,default=0)
    a=p.parse_args()
    if a.expanded_relin and not a.project_relin:p.error('select a public projection first')
    if (a.project_relin or a.tail_one) and not a.word_chain:p.error('projection or wide tail needs a word chain')
    if a.merge_direct and not a.word_chain:p.error('merging requires a word chain')
    if a.pair_style and not a.split_pair:p.error('pair-style requires split-pair')
    if a.pair_style>=6 and (a.front_guard<32 or not a.lift_final_front or (a.store_first and a.pair_style!=9)):
        p.error('pair styles >=6 require a certified lifted front, and stored rows need 9')
    if a.split_pair and not set(a.variants)<=set(COMPOSED):p.error('split-pair requires composed weights')
    if len(set(a.variants))!=len(a.variants):p.error('each long candidate is evaluated only once')
    check(a.threads>0 and a.shards>=0 and a.tile>0,'thread policy')
    root=a.bundle.resolve();out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    read_begin=stamp()
    c=runner.load_pickle(root/'input.pkl')['cipher']
    read_time=delta(read_begin,stamp())
    engine=Resident(root,a);results=[];sigs=None
    if engine.cfg.get('phase_rns'):
        check(a.word_chain and a.bitlane and a.word_crt and a.evalmod=='complex','native product configuration')
        check((engine.wordops.native_split is None)==a.expanded_product,'control path')
    else:check(not a.expanded_product,'expanded control expects native plan')
    engine.stats['input_read']=read_time
    def save(file,obj):file.write_text(json.dumps(obj,indent=2,default=int)+'\n')
    if engine.chain and a.threads>=32:
        from code_pages import prefetch
        t=stamp()
        engine.stats['prefetch']=prefetch()
        if a.resident_code:
            from code_pages import protect
            engine.stats['resident_code']=protect()
        engine.stats['code_read']=delta(t,stamp())
    save(out/'offline.json',engine.stats)
    print('resident',engine.stats,flush=True)
    try:
        for i,variant in enumerate(a.variants):
            name=f'{i:02}-{variant}';d=out/name;d.mkdir()
            engine.select(variant)
            start=stamp()
            store,stats=engine.run(c,variant,a.cycles,a.until)
            end=stamp()
            if engine.chain and engine.chain.events:engine.chain.events.report(stats)
            td=stamp()
            if engine.chain:store={k:(v.original() if hasattr(v,'original') else v) for k,v in store.items()}
            conversion=delta(td,stamp())
            td=stamp();sig={k:digest(v) for k,v in store.items()};analysis=delta(td,stamp())
            tw=stamp()
            for k,v in store.items():runner.save_pickle(d/(k+'.pkl'),dict(cipher=v))
            io=delta(tw,stamp())
            record=dict(name=name,profile=a.profile,spectra=a.spectra,bitlane=a.bitlane,compose_back=a.compose_back,prepare_square=a.prepare_square,late_diagonal=a.late_diagonal,evalmod=a.evalmod,baby=a.baby,schedule=a.schedule,stages=stats,outer_in_memory=delta(start,end),
                        digest_time=analysis,post_conversion=conversion,word_chain=a.word_chain,word_crt=a.word_crt,merge_direct=a.merge_direct,split_pair=a.split_pair,pair_style=a.pair_style,write_io=io,hashes=sig)
            record.update(front_guard=a.front_guard,back_guard=a.back_guard,wire_dot=a.wire_dot,lift_final_front=a.lift_final_front,store_first=a.store_first,resident_code=a.resident_code,project_relin=a.project_relin,expanded_relin=a.expanded_relin,tail_one=a.tail_one,map_rows=a.map_rows,reuse_moves=a.reuse_moves,merge_scale=a.merge_scale,key_headroom=a.key_headroom,even_square=a.even_square,joint=a.joint,joint_guard=a.joint_guard,phase_flow=a.phase_flow,axis_diagonal=a.axis_diagonal,fp_axis=a.fp_axis,direct_leaf=a.direct_leaf,level_basis=a.level_basis,twice_basis=a.twice_basis,batch_phase=a.batch_phase,fit24=a.fit24,shared_return=a.shared_return,coadd=a.coadd,short_cube=a.short_cube,merge_low=a.merge_low,coset_order=a.coset_order,tail_digits=a.tail_digits,split_radix=a.split_radix,light_aux=a.light_aux,tilt=a.tilt,spectrum_work=a.spectrum_work)
            if engine.cfg.get('phase_rns'):
                record['phase_rns']=True;record['expanded_product']=a.expanded_product
                record['phase_moduli']=engine.cfg['phase_rns']
            record['native_batches']=[[*r[:-1], *np.diff(r[-1],prepend=0.).tolist()] for r in engine.wordops.bank.detail]
            results.append(record)
            save(d/'summary.json',record)
            if sigs is None:sigs=sig
            check(sig==sigs,'cross-variant exact comparison failed')
            print(name,'exact',[(r['stage'],round(r['measure']['wall_s'],3)) for r in stats],flush=True)
            del store
    finally:engine.ev.close()
    save(out/'status.json',dict(completed=True,runs=len(results),variants=a.variants,checked=len(sigs),compared=len(results)>1))
if __name__=='__main__':main()
