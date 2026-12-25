"""Contiguous signed-word data plane for the complete composed evaluator.
No intermediate Python coefficient arrays between F1 and the end of B3.
After the timer, inspection can materialize conventional reference ciphertexts.
"""
from dataclasses import dataclass
from time import perf_counter
import math
import numpy as np
from words import Pair,packed,unpacked,extent
from forward129 import check
import run_distributed_bootstrap as runner

@dataclass
class Record:
    value:np.ndarray
    M:int
    single:bool=False
    def original(self):
        xs=unpacked(self.value)
        d={j:runner.Cipher(a,b,self.M) for j,(a,b) in enumerate(xs)}
        return d[0] if self.single else d

class Chain:
    def __init__(self,engine,root):
        self.eng=engine;self.op=op=engine.wordops;self.ev=ev=engine.ev
        c=engine.cfg;self.q=q=int(c['q']);self.Q=Q=int(c['Q'])
        self.E,E1,self.D=map(int,c['linear_weight_scales']['forward'])
        self.P=ev.ks_special_prime;self.N=op.N
        check(engine.late_diagonal and engine.prepare_square and engine.return_comp and
              engine.composed.include_skip and engine.opt.variants==['tensor3'] and
              not engine.opt.until and engine.opt.cycles==2 and self.E==E1,'word chain configuration')
        self.front_end=op.M[0];self.back_start=op.M[-1]
        check(self.back_start==q**3*self.D**2,'return boundary')
        self.projections={}
        for label,h,m in [('phase',engine.coeff.diag,Q//self.E),
                          ('entry',engine.coeff.entry,self.back_start),('mask',engine.coeff.project,q**3)]:
            plain=Pair(packed(np.stack([h,np.zeros_like(h)],axis=1),m),0)
            peak=max(map(abs,h.flat))
            self.projections[label]=(plain,int(peak),m)
        assert c['full64'] and c['S']==20832 and c['t0']==1
        gain=np.load(root/'G0.npy').astype(object)
        offset=np.load(root/'offset.npy').astype(object)
        op.plus=packed([[offset,np.zeros_like(offset)]],q)
        self.projections['gain']=(Pair(packed(np.stack([gain,np.zeros_like(gain)],axis=1),q*q),0),int(max(abs(gain[0]))),q*q)
        self.exit_scalar=round(c['exit_scale'])
        assert abs(self.exit_scalar/c['exit_scale']-1)<1e-11
        self.extra=12*engine.composed.fulltop+1
        self.shift=engine.flat.get('skip_shifts',[0,0,0])
        self.events=None
        if engine.opt.profile:
            from arith_profile import Events
            self.events=Events(engine)
        check(max(self.shift)<=30 and q//2<<max(self.shift)<=engine.composed.gadget**2//2,'small lift')
    def diagonal(self,name,x,M,n):
        op=self.op
        plain,peak,m=self.projections[name]
        check(m==M and x.shape==plain.data.shape,'projection level')
        z=op.raw([(Pair(x,0),plain)],M,False,peak)
        if name=='phase':
            row=[op.linear([(1,z[1,:2]),(sign,z[0,:2])],n,before=M,num=n,den=M) for sign in (1,-1)]
            return np.stack(row)
        return op.linear([(1,z[:,:2])],n,before=M,num=n,den=M)
    def small(self,src):
        # A single small input represents (x,0). The unused imaginary
        # component is identically zero. The caller controls the fixed lift.
        x=self.op.linear([(1,src)],self.extra)
        self.op.basis(x,True)
        a=np.zeros((1,2,self.N,x.shape[-1]),np.uint64)
        a[0,0]=x
        return a
    def back(self,stage):
        a=self.eng.return_comp
        return a.last if stage==5 and hasattr(a,'last') else a
    def prepared(self,stage,inputs):
        e=self.eng;op=self.op
        if stage>=3:
            comp=self.back(stage);start,stop=comp.window[stage]
            digits=op.digits(inputs[:,1],comp.depth)
            a=digits.reshape(-1,2,comp.depth,self.N,digits.shape[-1]).transpose(0,2,1,3,4)
            return comp,np.ascontiguousarray(a.reshape(-1,2,self.N,digits.shape[-1])),comp.weights[start:stop]
        comp=e.composed
        if not stage:return comp,self.small(inputs[0,1]),comp.weights[2:3]
        d=comp.depth
        a=op.digits(inputs[:2,1],d).transpose(1,0,2,3)
        skip=op.digits(inputs[2:3,1],2)[0]
        skip=np.stack([skip,np.zeros_like(skip)],axis=1)
        z=np.concatenate((skip,a) if stage==1 else (a,skip))
        start=0 if stage==1 else 2
        return comp,z,comp.weights[start:start+d+2]
    def action(self,stage,inputs,M,drop,log):
        op=self.op
        if self.eng.composed.merge:
            comp=self.back(stage) if stage>=3 else self.eng.composed
            lines=self.eng.coeff.first_direct(self.eng,stage,inputs,M,comp.ps,log,getattr(comp,'projection',None))
            t=perf_counter()
            comp,z,weight=self.prepared(stage,inputs)
            result=comp.contract(z,weight,stage,M,log,t,lines=lines,drop=drop)
            log['merged_direct']=True
            return result
        direct=self.eng.coeff.main_direct(self.eng,stage,inputs,log,all_inputs=True,level=M)
        t=perf_counter()
        comp,z,weight=self.prepared(stage,inputs)
        other=comp.contract(z,weight,stage,M,log,t)[:len(direct)]
        t1=perf_counter()
        lift=op.linear([(1,other)],M,before=M*self.P,den=self.P)
        check(M%drop==0,'linear stage divisor')
        v=op.linear([(1,direct),(1,lift)],M//drop,before=M if drop!=1 else 0,den=drop)
        log['finish_s']=perf_counter()-t1
        return v

    def run(self,c,stamp,delta,labels):
        e=self.eng;op=self.op;q=self.q;Q=self.Q;D=self.D;E=self.E
        store={'input':c};stats=[];v=None
        check(c.modulus==q*q,'chain input')
        for cycle in (1,2):
            begin=stamp()
            if self.events:self.events.part=(cycle,'bootstrap')
            if v is None:
                v=self.diagonal('gain',packed([[c.c0,c.c1]],q*q),q*q,q)
                store['weighted-input']=Record(v,q,True)
            lift_start=perf_counter()
            y=op.linear([(1,v)],Q);M=Q
            lift_elapsed=perf_counter()-lift_start
            source=y
            for i,label in enumerate(labels):
                start=stamp();info={}
                if i==0:info['mod_up_s']=lift_elapsed
                if self.events:self.events.part=(cycle,label)
                if i==0:
                    if e.unified:y=self.action(0,y,M,1,info)
                    else:
                        a,b=unpacked(y)[0]
                        row=e.layer(0,{0:runner.Cipher(a,b,Q)},'tensor3',info)
                        y=packed([[row[j].c0,row[j].c1] for j in range(2)],Q)
                elif i in (1,2):
                    if i==2 and e.composed.lift3:
                        check(M*E==Q,'last lift modulus')
                        # Multiplication by E maps a wrap by M to one by Q.
                        h=op.linear([(E<<self.shift[i],source)],Q)
                        v=op.linear([(E,y)],Q)
                        y=self.action(i,np.concatenate([v,h]),Q,E,info)
                        info['front_lift']=E
                    else:
                        h=op.linear([(1<<self.shift[i],source)],M)
                        y=self.action(i,np.concatenate([y,h]),M,E if i==1 else 1,info)
                    if i==1:M//=E
                    else:
                        if e.opt.front_detail:store[f'cycle{cycle}-F3pre']=Record(y,M)
                        t=perf_counter();y=self.diagonal('phase',y,M,self.front_end)
                        M=self.front_end;info['diagonal_s']=perf_counter()-t
                elif i==3:
                    check(M==self.front_end,'phase input')
                    y,details=op.evaluate(y,e.opt.evalmod,e.opt.baby)
                    info.update(details);M=self.back_start
                elif i in (4,5,6):
                    j=i-4
                    if not j:
                        t=perf_counter()
                        a=op.linear([(1,y[1]),(-1,y[0])],M)
                        b=op.linear([(1,y[0]),(1,y[1])],M)
                        y=self.diagonal('entry',np.stack([a,b]),M,M)
                        entrance=y
                        info['return_entry_s']=perf_counter()-t
                    else:
                        u=1<<sum(e.back_matrix['bits'][1:1+j])
                        skip=op.linear([(u,entrance)],M,before=self.back_start,den=self.back_start//M)
                        y=np.concatenate([y,skip])
                    y=self.action(i-1,y,M,D if j<2 else 1,info)
                    if j<2:M//=D
                    else:
                        t=perf_counter()
                        if cycle==1:
                            partner=op.linear([(self.exit_scalar,y)],q*q,before=M,den=q)
                            store['partner']=Record(partner,q*q,True)
                        y=self.diagonal('mask',y,M,q*q)
                        M=q*q;info['project_slots_s']=perf_counter()-t
                else:raise AssertionError(label)
                end=stamp()
                stats.append(dict(cycle=cycle,stage=label,measure=delta(start,end),detail=info))
                if e.opt.checkpoints:store[f'cycle{cycle}-{label}']=Record(y,M)
            stats.append(dict(cycle=cycle,stage='bootstrap',measure=delta(begin,end)))
            store[f'bootstrap-{cycle}']=Record(y,M,True)
            if cycle==1:
                start=stamp()
                if self.events:self.events.part=(cycle,'square-add')
                v=op.middle(y,partner);end=stamp()
                stats.append(dict(cycle=1,stage='square-add',measure=delta(start,end)))
                store['square-add']=Record(v,q,True)
        return store,stats
