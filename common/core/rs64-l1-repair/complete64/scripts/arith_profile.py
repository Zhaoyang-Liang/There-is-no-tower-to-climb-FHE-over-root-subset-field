"""Exploratory profiling of the top-level arithmetic calls, on the driver thread.
Record event boundaries only. No analysis, aggregation or I/O until after
the evaluator has returned. Exclusive time subtracts nested intervals.
"""
from time import perf_counter_ns, process_time_ns

class Events:
    def __init__(self,engine):
        self.events=[]
        self.part=None
        op=engine.wordops
        def wrap(owner,name,tag):
            f=getattr(owner,name)
            def record(*args,**kwargs):
                append=self.events.append
                part=self.part
                append((part,tag,True,perf_counter_ns(),process_time_ns()))
                result=f(*args,**kwargs)
                append((part,tag,False,perf_counter_ns(),process_time_ns()))
                return result
            setattr(owner,name,record)
        for name in ('linear','rns','basis','digits','switch','raw','mov','mul','recover'):
            wrap(op,name,name)
        wrap(op.convert,'reconstruct','crt')
        if op.split:
            wrap(op.split,'raw','multiply_kernel')
            wrap(op.split,'relin','relinearize_kernel')
        if op.native_split:
            wrap(op.native_split,'raw','multiply_kernel')
            wrap(op.native_split,'raw_group','multiply_kernel')
        if op.joined is not None:
            for plan in op.joined.plans.values():
                if hasattr(plan,'kernel'):wrap(plan.kernel,'relin','relinearize_kernel')
        if getattr(engine,'coeff',None):wrap(engine.coeff,'first_direct','direct')
        for item in (getattr(engine,'composed',None),getattr(engine,'return_comp',None)):
            if item:
                wrap(item,'contract','contract')
                if hasattr(item,'last'):wrap(item.last,'contract','contract')

    def report(self,stages):
        # Every stage is disjoint. Nested intervals must have the same label.
        stack=[];out={}
        for part,tag,begin,tick,cpu in self.events:
            assert part is not None
            if begin:
                assert not stack or stack[-1][0]==part
                stack.append([part,tag,tick,cpu,0,0])
            else:
                p,q,t,u,child,child_cpu=stack.pop()
                assert p==part and q==tag and 0<=child<=tick-t
                assert 0<=child_cpu<=cpu-u
                if stack:
                    stack[-1][-2]+=tick-t
                    stack[-1][-1]+=cpu-u
                item=out.setdefault(part,{}).setdefault(tag,dict(calls=0,inclusive_ns=0,self_ns=0,cpu_ns=0,self_cpu_ns=0))
                item['calls']+=1
                item['inclusive_ns']+=tick-t
                item['self_ns']+=tick-t-child
                item['cpu_ns']+=cpu-u
                item['self_cpu_ns']+=cpu-u-child_cpu
        assert not stack
        for row in stages:
            part=(row['cycle'],row['stage'])
            if part not in out:continue
            ops=out.pop(part)
            elapsed=sum(v['self_ns'] for v in ops.values())
            assert elapsed<=row['measure']['wall_s']*1e9+10000,part
            row['arithmetic']=ops
        assert not out

