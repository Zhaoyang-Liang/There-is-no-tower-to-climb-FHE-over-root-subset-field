"""Single-axis public evaluator. Does not modify the reference checkpoints."""
from init122 import *
from capture122 import capture,CollectDigits
from types import SimpleNamespace
from native import native,load,fields
from fast_axis import both_lib,apply_both
from relin122 import Square

def layout_flow(cfg):
    # Read from the bundle itself. Only layouts with 2 lanes at EvalMod are supported.
    layout=[]
    count=1
    for dr,i,_,_ in flow:
        if dr=='evalmod':
            check(count==2,'EvalMod expects two lanes')
            layout.append((dr,i,2,2))
            continue
        entries=cfg['stages'][dr][i]
        check(entries and all(0<=a['input']<count for a in entries),'input outside current layout')
        outputs=sorted(set(a['output'] for a in entries))
        check(outputs==list(range(len(outputs))),'non-contiguous outputs')
        layout.append((dr,i,count,len(outputs)))
        count=len(outputs)
    check(count==1,'return layout')
    return layout

class Joint:
    def __init__(self,ev,native_keys=True):
        self.ev=ev
        self.library=both_lib()
        self.nat=native() if native_keys else None
        self.plan=None
    def load(self,key,l,W,ps,parallel):
        if self.nat is not None:return load(self.nat,key,l,W,ps,parallel)
        return residues(self.ev.A.normalize([key[j] for j in range(l)],W),ps)
    def layer(self,step,inputs):
        ev=self.ev
        dr,i,nin,nout=layout_flow(ev.cfg)[step]
        check(dr!='evalmod' and sorted(inputs)==list(range(nin)),'axis input')
        ev.layer_id=(dr,i)
        entries=ev.cfg['stages'][dr][i]
        scale=runner.weight_scale(ev.cfg,dr,i)
        groups=[]
        start=monotonic()
        stats=dict(stage=names[step],edge_count=len(entries),outputs=nout,group_s=[])
        if self.plan:self.plan.begin(inputs)
        try:
            for a in range(0,nout,2):
                labels=list(range(a,min(a+2,nout)))
                edges=[e for e in entries if e['output'] in labels]
                t=monotonic()
                g=capture(ev,inputs,edges,labels,scale,i)
                groups.append(g)
                stats['group_s'].append(monotonic()-t)
                if ev.A.m==64:print('group',names[step],labels,stats['group_s'][-1],flush=True)
        finally:
            if self.plan:stats['input_cache']=self.plan.end()
        stats.update(trace_s=monotonic()-start,trace_primes=[len(g.ps) for g in groups],
                     moment_bytes=sum(g.moments.nbytes for g in groups),unique=sum(g.unique for g in groups))
        result=self.join(groups,scale,stats)
        stats['elapsed_s']=monotonic()-start
        return result,stats

    def join(self,groups,scale,stats):
        ev=self.ev
        m=ev.A.m
        ids=[o for g in groups for o in g.labels]
        M=groups[0].M
        check(ids==list(range(len(ids))) and all(g.M==M for g in groups),'column labels')
        order=[i*(m-3)+j for j in range(m-3) for i in range(3)]
        sink=AxisSink(ev,M,len(ids),max(a.bound for a in groups))
        buf=np.empty((len(sink.primes),sink.digits,len(ids),ev.A.n),dtype=np.uint64)
        stats.update(digits=sink.digits,public_rows=len(order)*sink.digits,primes=len(sink.primes))
        totals=Counter()
        stages=np.zeros(len(fields))
        for pos,key in enumerate(order):
            t=monotonic()
            def single(j):
                g=groups[j]
                target=buf[:,:,g.labels[0]:g.labels[-1]+1,:]
                tmp=CollectDigits(sink,len(g.labels),target)
                tmp.ev=SimpleNamespace(A=ev.A,B=ev.B,base=ev.base,bridge=ev.bridge,threads=1,split_digits=False,parallel=lambda fun,n:[fun(q) for q in range(n)])
                AxisSink.accept(tmp,g.moments,pos+1,[key],g.ps,g.bound)
            ev.parallel(single,len(groups))
            t1=monotonic()
            pub=self.load(ev.ek[key],sink.digits,sink.work,sink.primes,ev.parallel)
            t2=monotonic()
            stages+=apply_both(self.library,ev,sink,pub,buf)
            totals.update(digits_s=t1-t,public_s=t2-t1,spectral_s=monotonic()-t2)
            sink.seen.add(key)
            del pub
            if m==64 and (pos+1)%30==0:print('directions',pos+1,dict(totals),flush=True)
        t=monotonic()
        z=ev.A.normalize(np.concatenate([g.z for g in groups],axis=0)+sink.finish(),M)
        result={o:ev.rescale(runner.Cipher(x,y,M),scale) for o,(x,y) in zip(ids,z)}
        stats.update(totals,finish_s=monotonic()-t,thread_s=dict(zip(fields,stages)))
        return result

def reference(ev,step,inputs):
    dr,i,nin,nout=layout_flow(ev.cfg)[step]
    if step==3:return {o:ev.evalmod(c,ev.cfg['r'],ev.cfg['degree'],ev.cfg['asin_degree']) for o,c in inputs.items()}
    ev.layer_id=(dr,i)
    entries=ev.cfg['stages'][dr][i]
    scale=runner.weight_scale(ev.cfg,dr,i)
    res0={}
    for a in range(0,nout,2):
        ids=list(range(a,min(a+2,nout)))
        group=[e for e in entries if e['output'] in ids]
        out,_=ev.batch(inputs,group,ids,scale,None,i)
        res0.update(out)
    return res0

def initial(root,cfg):
    c=runner.load_pickle(root/'distributed/cycle-0/input.pkl')['cipher']
    return {0:runner.Cipher(c.c0.copy(),c.c1.copy(),int(cfg['Q']))}


