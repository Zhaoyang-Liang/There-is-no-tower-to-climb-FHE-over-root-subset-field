"""Optional in-memory exact evaluator. All caches are private to an immutable parameter bundle."""
from base import *
from system_plan import choose,layout,MiB,schedule
from numerical import Numerical,dispatch,compile_fast
from lib import compile_stream,idx
from transpose import compile_transpose
from engine import AxisSink
from math import comb,prod
import sys
from collections import Counter
from key_cache import KeyCache

def compile_join():
    lib=build_cpp(HERE/'shared.cpp')
    lib.spectra.argtypes=header+[arr,integer,arr]
    lib.joint_layer.argtypes=header+[arr,integer,integer,arr,integer,integer,idx,integer,arr,
                                   arr,integer,idx,integer,word,arr,integer,integer]
    return lib


class ResidentSink(AxisSink):
    def consume(self,ids,digits):
        ev,A=self.ev,self.ev.A
        rows=len(ids)*self.digits
        shape=(len(self.primes),rows,2,comb(2*A.m,3))
        token=('keys',self.work,tuple(ids),self.digits,tuple(self.primes))
        if not ev.key_spectra or not ev.room(token,prod(shape)*8):
            return super().consume(ids,digits)
        t=monotonic()
        spec=ev.bank.get(token)
        if spec is None:
            spec=np.empty(shape,dtype=np.uint64)
            rows0=[ev.ek[i][j] for i in ids for j in range(self.digits)]
            public=residues(A.normalize(rows0,self.work),self.primes)
            def init(j):
                if ev.cache.lib.prepare_public(A.m,self.primes[j],A.schur.kernels[j].omega,public[j],rows,spec[j]):
                    raise ArithmeticError('Invalid key spectra')
            ev.parallel(init,len(self.primes))
            ev.save(token,spec)
        else:ev.events['key_spectrum_hits']+=1
        self.detail['public_rows']+=monotonic()-t
        t=monotonic()
        dispatch(ev,self.primes,lambda p,w,j,n:ev.fast.switch_block(A.m,p,w,n,spec[j:],digits[j:],rows,
                                                                    self.outputs,self.state[j:],0))
        self.detail['spectral']+=monotonic()-t
        self.seen.update(ids)


class ObservedKey:
    def __init__(self,base,ev):
        self.key=base
        self.ev=ev
        self.path,self.metadata=base.path,base.metadata
    def __len__(self):return len(self.key)
    def __getitem__(self,i):
        self.ev.events['packed_key_row_loads']+=1
        if i==0 and self.ev.active==('forward',0):
            key=('first',self.path)
            if key in self.ev.bank:
                self.ev.events['packed_key_row_loads']-=1
                return self.ev.bank[key]
            row=np.asarray(self.key[i],dtype=object)
            cost=sum(sys.getsizeof(x) for x in row.flat)+row.nbytes
            if self.ev.room(key,cost):
                self.ev.save(key,row)
                self.ev.used+=cost-row.nbytes
                self.ev.costs[key]=cost
            return row
        return self.key[i]
    def close(self):self.key.close()


class ReduceGroup(MemoryError):
    pass


class Evaluator(Numerical,FixedSession):
    def reserve_work(self,amount):
        # Never evict ciphertexts. Drop only optional representations of immutable public data.
        # Keep room for the largest already observed layer on the next refresh.
        self.max_work=max(self.max_work,min(amount,self.capacity+self.working))
        self.admit=self.capacity+self.working-self.max_work
        for kind in ('trace','diagonal','keys','first'):
            if self.used<=self.admit:break
            for key in list(self.bank):
                if self.used<=self.admit:break
                if key[0]==kind:
                    self.used-=self.costs.pop(key)
                    del self.bank[key]
                    self.events['evicted_spectra']+=1
        if self.used>self.admit:
            for key in list(self.plans):
                if self.used<=self.admit:break
                self.used-=self.plan_cost.pop(key)
                del self.plans[key]
                self.events['evicted_plans']+=1

    def room(self,key,amount):
        return key in self.bank or self.used+amount<=min(self.capacity,self.admit)
    def save(self,key,x):
        if not self.room(key,x.nbytes) or key in self.bank:raise MemoryError('Cache admission')
        x.flags.writeable=False
        self.bank[key]=x
        self.costs[key]=x.nbytes
        self.used+=x.nbytes
        self.events[key[0]+'_stored']+=x.nbytes
    def layer(self,inputs,direction,stage,preloaded=None):
        key=direction,stage
        self.layer_id=key
        self.active=key if preloaded is None and key in self.frozen else None
        if preloaded is None and key not in self.frozen and key==('forward',0) and self.transpose:
            self.events['weight_blocks_loaded']+=len(self.cfg['stages'][direction][stage])
        old_group=self.group
        # For large rings, choose a group before materialising the integer blocks.
        if self.auto_group and self.A.m>8:
            entries=self.cfg['stages'][direction][stage]
            labels=sorted(set(e['output'] for e in entries))
            counts=Counter(e['output'] for e in entries)
            reserve=self.working+self.capacity-self.used
            # Approximate cost of one Schur weight plus a streamed integer source.
            per=(self.B.d+1)*self.A.n*(72 if self.active is not None else 136)
            def fits(g):
                return max(sum(counts[j] for j in labels[i:i+g]) for i in range(0,len(labels),g))*per<=reserve//2
            for g in sorted(set([len(labels),8,6,4,2,1]),reverse=True):
                if g<=len(labels) and fits(g):
                    self.group=g
                    break
            else:
                raise MemoryError('Insufficient free memory for one integer weight group')
        try:return super().layer(inputs,direction,stage,preloaded)
        finally:
            self.active=None
            self.group=old_group
    def batch(self,inputs,entries,labels,divisor,preloaded,stage):
        self.group_ids=tuple(labels)
        if (self.layer_id,self.group_ids) in self.divisions:
            return self.divide(inputs,entries,labels,divisor,preloaded,stage)
        if preloaded is None:self.events['weight_blocks_loaded']+=len(entries)
        signature=(self.active,self.group_ids)
        if self.active is None or not self.reuse_plans or signature not in self.plans:
            try:
                return super().batch(inputs,entries,labels,divisor,preloaded,stage)
            except ReduceGroup:
                pass
            return self.divide(inputs,entries,labels,divisor,preloaded,stage)
        start=monotonic()
        self.events['plan_hits']+=1
        ww,edges,diag,dmap,norms,dnorms=self.plans[signature]
        A,B=self.A,len(labels)
        ids=sorted({e['input'] for e in entries})
        pairs=[(inputs[i].c0,inputs[i].c1) for i in ids]
        M=inputs[ids[0]].modulus
        if any(inputs[i].modulus!=M for i in ids) or np.shape(pairs)!=(len(ids),2,A.n):
            raise ValueError('Input dimension or level')
        sizes=[max(sum(abs(int(y)) for y in x) for x in pair) for pair in pairs]
        mx=[max(abs(int(y)) for x in pair for y in x) for pair in pairs]
        rows=[0]*B
        directly=[0]*B
        for j,i,o,_ in edges:rows[o]+=norms[j]*sizes[i]
        if not max(rows):
            return super().batch(inputs,entries,labels,divisor,preloaded,stage)
        for j,i,o,_ in dmap:directly[o]+=dnorms[j]*mx[i]
        dbound=384*max(directly)
        bound=max(dbound,self.trace_bound(rows,norms,edges,pairs))
        primes=ensure_primes(A,bound)
        z=np.zeros((B,2,A.n),dtype=object)
        stats=dict(outputs=B,load=0,trace=0,switch=0,peak_moment_bytes=0,peak_trace_bytes=0,
                   prepare=monotonic()-start,direct=0,edges=len(entries),nonzero=len(edges),
                   unique=len(ww),diagonal_fused=True,diagonal_unique=len(diag))
        try:
            self.trace_and_switch(M,primes,bound,ww,pairs,edges,diag,dmap,True,dbound,z,stats)
        except ReduceGroup:
            return self.divide(inputs,entries,labels,divisor,preloaded,stage)
        result={}
        for label,(a,b) in zip(labels,A.normalize(z,M)):
            result[label]=self.rescale(runner.Cipher(a,b,M),divisor)
            self.counts['trace_layers']+=1
        return result,stats

    def divide(self,inputs,entries,labels,divisor,preloaded,stage):
        if len(labels)==1:raise MemoryError('One output with one prime exceeds the available work budget')
        self.divisions.add((self.layer_id,tuple(labels)))
        # Split the independent outputs only. Each still consumes every required input.
        mid=len(labels)//2
        outputs={}
        stats=dict(load=0,prepare=0,direct=0,trace=0,switch=0,groups=[])
        for part in (labels[:mid],labels[mid:]):
            selected=[e for e in entries if e['output'] in part]
            y,record=self.batch(inputs,selected,part,divisor,preloaded,stage)
            outputs.update(y)
            stats['groups'].append(record)
            for fld in ['load','prepare','direct','trace','switch']:stats[fld]+=record[fld]
        self.events['split_groups']+=1
        return outputs,stats

    def trace_and_switch(self,M,primes,bound,weights,components,edges,diagonal,dmap,joint,dbound,z,stats):
        A=self.A
        m,N,d,B=A.m,A.n,self.B.d,len(z)
        ni,nw,nd=len(components),len(weights),len(diagonal)
        signature=(self.active,self.group_ids)
        if self.active is not None and self.reuse_plans and signature not in self.plans and joint:
            # Cache public transforms and their norms only. Bounds involving inputs are recomputed.
            need=(nw*d+nd)*N*64+edges.nbytes+dmap.nbytes
            if self.used+need<=min(self.capacity,self.admit):
                norm=lambda row:sum(abs(int(t)) for t in row.flat)
                self.plans[signature]=(weights,edges,diagonal,dmap,list(map(norm,weights)),list(map(norm,diagonal)))
                self.plan_cost[signature]=need
                self.used+=need
                self.events['plan_bytes_estimate']+=need
        P=self.ks_special_prime
        l,largest=0,0
        while largest<max(1,min(M//2,bound)):largest=largest*self.base+(self.base-1)//2;l+=1
        sb=384*N*6*(self.base//2)*((M*P)//2)*d*l
        wide=self.wide and self.layer_id==('backward',0) and l==3 and m==8
        if wide:
            top=(M//2+self.base//2)//self.base
            if top>self.base:raise ArithmeticError('High digit too wide')
            l=2
            sb=384*N*6*(self.base//2+top)*((M*P)//2)*d
        proposed=ensure_primes(A,sb+P*dbound)
        nt,nk=len(primes),len(proposed)
        sizes=layout(m,nt,nk,ni,B,nw,nd,l,self.tile,self.threads)
        # A group that has no retained plan owns temporary Schur coefficients.
        charge=(nw*d+nd)*N*64 if m>8 and signature not in self.plans else 0
        self.reserve_work(sum(v for k,v in sizes.items() if not k.endswith('cache'))+charge)
        free=self.working+self.capacity-self.used-charge
        plan=schedule(m,nt,nk,ni,B,nw,nd,l,self.tile,self.width,self.threads,free,
                      allow_full=self.use_full and joint)
        stats['planner']=plan
        if plan['mode']=='smaller_group':raise ReduceGroup()
        self.admit=min(self.admit,free+self.used-plan['active'])
        if plan['mode']!='full':
            if wide:raise MemoryError('The explicit two-digit trial requires a full trace window')
            self.events['windowed_layers']+=1
            saved=self.schedule,self.residue_limit,self.width
            try:
                self.schedule,self.residue_limit,self.width=plan['mode'],plan['residue'],plan['width']
                return super().trace_and_switch(M,primes,bound,weights,components,edges,diagonal,dmap,joint,dbound,z,stats)
            finally:
                self.schedule,self.residue_limit,self.width=saved
        merge=self.merge and nt<=nk and (not self.select_merge or nk-nt<=max(3,nt//3))
        sink=ResidentSink(self,M,B,bound)
        sink.wide=wide
        sink.digits=l
        sink.bound=sb+(P*dbound if merge else 0)
        sink.primes=ensure_primes(A,sink.bound)
        if len(sink.primes)!=len(sink.state):
            del sink.state
            sink.state=np.zeros((len(sink.primes),B,2,comb(2*m,3)),dtype=np.uint64)
        full=sink.primes if merge else primes
        if merge and list(full[:nt])!=list(primes):raise ArithmeticError('Incompatible CRT plans')
        t=monotonic()
        key=('trace',self.active,self.group_ids,tuple(primes))
        store=self.active is not None
        hot=store and self.trace_spectra and self.room(key,sizes['trace_cache'])
        wt=self.bank.get(key) if hot else None
        if wt is None:
            wt=residues(weights,primes)
            self.events['weight_rns_conversions']+=1
            if hot:
                s=np.empty((nt,nw*(m-2)*comb(2*m,2)*(2*m)),dtype=np.uint64)
                def pack(j):
                    if self.joint_lib.spectra(m,primes[j],A.schur.kernels[j].omega,wt[j],nw,s[j]):
                        raise ArithmeticError('Invalid trace spectra')
                self.parallel(pack,nt)
                wt=s
                self.save(key,wt)
        else:self.events['trace_spectrum_hits']+=1
        key=('diagonal',self.active,self.group_ids,tuple(full))
        dd=self.bank.get(key) if store else None
        if dd is None:
            dd=residues(diagonal,full)
            if store and self.room(key,dd.nbytes):self.save(key,dd)
        cc=residues(components,full)
        t1=monotonic()
        traces=np.empty((nt,B,d+1,N),dtype=np.uint64)
        dr=sink.state if merge else np.empty((nt,2*B*N),dtype=np.uint64)
        def run(j):
            p=full[j]
            ix=j if j<nt else 0
            rc=self.joint_lib.joint_layer(m,p,A.schur.kernels[j].omega,wt[ix],nw,int(hot),cc[j],ni,B,
                edges,len(edges),traces[ix],dd[j],nd,dmap,len(dmap),P%p,dr[j],int(merge),int(j<nt))
            if rc:raise ArithmeticError(('Joint layer',rc))
        self.parallel(run,len(full))
        t2=monotonic()
        if not merge:
            z+=A.from_schur(reconstruct(dr,primes,dbound,M).reshape(2*B,N)).reshape(B,2,N)
        z[:,0]+=A.from_schur(reconstruct(traces[:,:,0,:].reshape(nt,-1),primes,bound,M).reshape(B,N))
        t3=monotonic()
        ids=[a*(m-3)+b for b in range(m-3) for a in range(3)]
        for pos in range(0,d,self.tile):
            sink.accept(traces,1+pos,ids[pos:pos+self.tile],primes,bound)
        z+=sink.finish()
        end=monotonic()
        stats.update(trace=t3-t,trace_convert=t1-t,trace_kernel=t2-t1,trace_finish=t3-t2,
                     switch=end-t3,trace_primes=nt,switch_primes=len(sink.primes),digits=sink.digits,
                     merge=merge,hot=hot,peak_trace_bytes=traces.nbytes,peak_moment_bytes=nt*B*d*N*8,
                     state_bytes=sink.state.nbytes,convolution_passes=1,**sink.detail)
        self.events['merged_layers' if merge else 'resident_layers']+=1


def build(root,threads=None,budget=None,*,preload=True,trace_spectra=True,key_spectra=True,
          eval_workers=None,reuse_plans=True,wide=False,merge=True,select_merge=False,native_eval=True,pair_double=True,use_full=True,
          libs=None,stream=None,transpose_lib=None,joint_lib=None,fast=None,**opts):
    root=Path(root)
    cfg=json.loads((root/'manifest.json').read_text())
    small=cfg['m']==8
    threads,cap,limits=choose(threads,budget)
    disk=sum(p.stat().st_size for p in (root/'weights').glob('*.npy'))
    # WeightFile creates object arrays. Charge eight times the raw bytes plus small array overhead.
    preload=bool(preload and disk>0 and 8*disk+2*MiB<=cap//3)
    frozen_budget=8*disk+2*MiB if preload else 0
    available=cap-frozen_budget
    cache_max=available*57//100
    ek_limit=min(available//10,64*MiB)
    public_limit=min(available//24,6*MiB)
    working=available-cache_max-ek_limit-public_limit
    auto_group='group' not in opts
    if small:
        opts.setdefault('width',3)
        opts.setdefault('tile',5)
    else:
        opts.setdefault('group',2)
        opts.setdefault('tile',1)
        opts.setdefault('width',max(1,int((cfg['m']-3)**.5)))
    opts.setdefault('split_digits',True)
    opts.setdefault('residue_limit',max(1,working//2))
    opts.setdefault('transpose',small)
    opts.setdefault('degree_maps',small)
    ev=Evaluator(root,*(libs or libraries()),threads=threads,stream=stream or compile_stream(),
                  transpose_lib=transpose_lib or (compile_transpose() if opts['transpose'] else None),
                  public_limit=public_limit,preload=preload,**opts)
    ev.events=Counter()
    ev.ek=[ObservedKey(k,ev) for k in ev.ek]
    ev.sq=ObservedKey(ev.sq,ev)
    ev.fast=fast or compile_fast()
    ev.joint_lib=joint_lib or compile_join()
    ev.cache.limit=ek_limit
    ev.bank={}
    ev.reuse_plans=reuse_plans
    ev.plans={}
    ev.divisions=set()
    ev.auto_group=auto_group
    ev.active=None
    ev.layer_id=None
    ev.used=ev.max_work=0
    ev.costs={}
    ev.plan_cost={}
    ev.capacity=cache_max
    ev.admit=cache_max
    ev.working=working
    ev.limits=limits
    ev.budget=cap
    ev.use_full=use_full
    ev.native_eval=native_eval
    if eval_workers is not None and eval_workers<1:raise ValueError('eval_workers')
    ev.eval_workers=min(threads,eval_workers or (4 if small else threads))
    ev.pair_double=pair_double
    ev.key_spectra=key_spectra
    ev.trace_spectra=trace_spectra
    ev.wide=wide
    ev.merge=merge
    ev.select_merge=select_merge
    if preload:ev.events['weight_blocks_loaded']=sum(map(len,ev.frozen.values()))
    return ev
