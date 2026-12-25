"""Public evaluator with a streamed trace--balanced digit--switch pipeline."""
from pathlib import Path
from time import monotonic
import math
import json
import numpy as np
from kernels import (REF,runner,OptimizedEvaluator,compile_window,native_env,
                     ensure_primes,residues,reconstruct)
from key_cache import compile_keys
from batch_switch import compile_batch
from bridge import Sink,compile_bridge
from giant import compile_dot,product_sum,eval_bsgs


def libraries(recover=True):
    native_env()
    return (compile_window(recover),compile_keys(REF/'native'),compile_batch(REF/'native'),
            compile_bridge(),compile_dot())


def sparse_map(A):
    """Signed sources of the six Vandermonde terms. Last column is zero."""
    T=A.basis.subsets
    lookup=np.full((A.m,)*3,A.n,dtype=np.int64)
    lookup[tuple((T-[0,1,2]).T)]=np.arange(A.n)
    perms=((0,1,2),(1,2,0),(2,0,1),(0,2,1),(1,0,2),(2,1,0))
    return [lookup[tuple(np.sort(T-p,axis=1).T)] for p in perms]


class Fused(OptimizedEvaluator):
    def __init__(self,root,lib,keys_lib,batch_lib,bridge,dot,*,step=8,group=10,tile=3,
                 width=0,share=True,shift=False,join=True):
        super().__init__(root,lib,keys_lib,batch_lib,leaf=16,group=group,tile=tile)
        if width<0 or step==1 or step<0 or not self.fused_switch:
            raise ValueError('Require fused switching, a nonnegative window and step 0 or >=2')
        self.width=min(width or self.A.m-3,self.A.m-3)
        self.share=share
        self.shift=shift
        self.join=join
        self.step=step
        self.bridge=bridge
        self.dot_lib=dot
        self.src=sparse_map(self.A)

    def schur(self,x):
        x=np.asarray(x,dtype=object)
        y=np.zeros((*x.shape[:-1],x.shape[-1]+1),dtype=object)
        y[...,:-1]=x
        a,b,c,d,e,f=self.src
        return y[...,a]+y[...,b]+y[...,c]-y[...,d]-y[...,e]-y[...,f]

    def multiply(self,x,y):
        if x.modulus%min(x.modulus,y.modulus) or y.modulus%min(x.modulus,y.modulus):
            raise ValueError('Incompatible moduli')
        return product_sum(self,[(x,y)])

    def evalmod(self,c,doublings,cos_degree,asin_degree):
        if self.step and self.pair_product and not asin_degree and doublings>0 and cos_degree==127:
            return eval_bsgs(self,c,doublings,cos_degree,self.step,self.shift)
        return super().evalmod(c,doublings,cos_degree,asin_degree)

    def layer(self,inputs,direction,stage,preloaded=None):
        entries=self.cfg['stages'][direction][stage]
        divisor=runner.weight_scale(self.cfg,direction,stage)
        labels=sorted({e['output'] for e in entries})
        outputs={}
        records=[]
        for i in range(0,len(labels),self.group):
            subset=labels[i:i+self.group]
            group=[e for e in entries if e['output'] in subset]
            result,stats=self.batch(inputs,group,subset,divisor,preloaded,stage)
            records.append(stats)
            outputs.update(result)
        self.profile.append(dict(batches=records,**{k:sum(r[k] for r in records)
                             for k in ('load','prepare','direct','trace','switch')}))
        return outputs

    def batch(self,inputs,entries,labels,divisor,preloaded,stage):
        A=self.A
        N,d,L=A.n,self.B.d,A.m-3
        B=len(labels)
        ids=sorted({e['input'] for e in entries})
        components=[(inputs[i].c0,inputs[i].c1) for i in ids]
        M=inputs[ids[0]].modulus
        if any(inputs[i].modulus!=M for i in ids) or np.shape(components)!=(len(ids),2,N):
            raise ValueError('Inconsistent input ciphertexts')
        c_norms=[max(sum(abs(int(z)) for z in x) for x in pair) for pair in components]
        stats=dict(outputs=B,load=0,trace=0,switch=0,peak_moment_bytes=0,peak_trace_bytes=0)
        t=monotonic()
        weights,edges,partners=[],[],{}
        norms=[]
        direct=[[] for o in labels]
        row_norm=[0]*B
        diagonal=[]
        dmap=[]
        dpartners={}
        for e in sorted(entries,key=lambda e:e['input']):
            o,i=e['output'],e['input']
            u,v=labels.index(o),ids.index(i)
            if preloaded is None:
                tick=monotonic()
                runner.validate_weight_scale(self.root,e,self.cfg)
                a,w=(np.asarray(z,dtype=object) for z in runner.WeightFile(self.root/'weights'/e['name']))
                stats['load']+=monotonic()-tick
            else:
                a,w=preloaded[o,i]
            if a.shape!=(N,) or w.shape!=(d,N):
                raise ValueError('Inconsistent weight dimensions')
            if np.any(a):
                sv=self.schur(a)
                direct[u].append((sv,*components[v]))
                pair=dpartners.get((o^1,i-1)) if self.share and stage==1 and i%2 else None
                sg=1 if o%2 else -1
                if pair is not None and np.array_equal(sv,diagonal[pair] if sg>0 else -diagonal[pair]):
                    dmap.append((pair,v,u,sg))
                else:
                    dpartners[o,i]=len(diagonal)
                    dmap.append((len(diagonal),v,u,1))
                    diagonal.append(sv)
            if not np.any(w):
                continue
            sign=1
            partner=partners.get((o^1,i-1)) if self.share and stage==1 and i%2 else None
            if partner is not None:
                sign=1 if o%2 else -1
                other,idx=partner
                if not np.array_equal(w,other if sign==1 else -other):
                    partner=None
            if partner is None:
                idx,sign=len(weights),1
                sw=self.schur(w)
                weights.append(sw)
                norms.append(sum(abs(int(z)) for z in sw.flat))
                if self.share and stage==1 and i%2==0:
                    partners[o,i]=w,idx
            row_norm[u]+=norms[idx]*c_norms[v]
            edges.append((idx,v,u,sign))
        partners.clear()
        stats.update(prepare=monotonic()-t-stats['load'],edges=len(entries),
                     nonzero=len(edges),unique=len(weights))
        t=monotonic()
        z=np.zeros((B,2,N),dtype=object)
        joint=bool(self.join and dmap and edges and max(row_norm))
        dbound=0
        for u,rows in enumerate(direct):
            if rows:
                bound=384*sum(sum(abs(int(a)) for a in x)*max(max(abs(int(a)) for a in y)
                              for y in pair) for x,*pair in rows)
                dbound=max(dbound,bound)
                if bound and not joint:
                    z[u]=A.from_schur(A.schur.sum_mixed_pairs(rows,bound,M))
        stats['direct']=monotonic()-t
        if edges and max(row_norm):
            bound=self.trace_bound(row_norm,norms,edges,components)
            if joint:
                bound=max(bound,dbound)
                dmap=np.asarray(sorted(dmap),dtype=np.int32)
            primes=ensure_primes(A,bound)
            stats.update(diagonal_fused=joint,diagonal_unique=len(diagonal))
            edges=np.asarray(sorted(edges),dtype=np.int32)
            self.trace_and_switch(M,primes,bound,weights,components,edges,diagonal,dmap,joint,dbound,z,stats)
        result={}
        for o,(a,b) in zip(labels,A.normalize(z,M)):
            result[o]=self.rescale(runner.Cipher(a,b,M),divisor)
            self.counts['trace_layers']+=1
        return result,stats

    def trace_bound(self,row_norm,norms,edges,components):
        A=self.A
        return 108*(A.m+3)*3**8*max(row_norm)*int(A.coefficient_bound//(36*A.schur.coefficient_bound))

    def trace_and_switch(self,M,primes,bound,weights,components,edges,diagonal,dmap,joint,dbound,z,stats):
        A=self.A
        N,d,L,B=A.n,self.B.d,A.m-3,len(z)
        sink=Sink(self,M,B)
        chunk=max(1,min(len(primes),(32<<20)//(8*N*(len(weights)*d+len(components)*2))))
        stats.update(trace_primes=len(primes),switch_primes=len(sink.primes),digits=sink.digits,
                     state_bytes=sink.state.nbytes,full_moment_bytes=len(primes)*B*d*N*8,
                     trace_width=self.width)
        cache=None
        for first in range(0,L,self.width):
            tick=monotonic()
            width=min(self.width,L-first)
            scalar=int(first==0)
            traces=np.empty((len(primes),B,3*width+scalar,N),dtype=np.uint64)
            stats['peak_moment_bytes']=max(stats['peak_moment_bytes'],len(primes)*B*3*width*N*8)
            stats['peak_trace_bytes']=max(stats['peak_trace_bytes'],traces.nbytes)
            if scalar and joint:
                dr=np.empty((len(primes),2*B*N),dtype=np.uint64)
            for start in range(0,len(primes),chunk):
                ps=primes[start:start+chunk]
                ww,cc=cache if cache is not None else (residues(weights,ps),residues(components,ps))
                if chunk==len(primes) and width<L:
                    cache=ww,cc
                if scalar and joint:
                    dd=residues(diagonal,ps)
                for j,p in enumerate(ps):
                    k=start+j
                    params=(A.m,p,A.schur.kernels[k].omega,ww[j],len(weights),
                            cc[j],len(components),B,edges,len(edges))
                    if scalar and joint:
                        rc=self.lib.trace_direct(*params,width,traces[k],dd[j],len(diagonal),dmap,len(dmap),dr[k])
                    else:
                        rc=self.lib.trace_window(*params,first,width,traces[k])
                    if rc:
                        raise ArithmeticError(f'Trace failed ({rc})')
                del params,ww,cc
                if scalar and joint:
                    del dd
            if scalar and joint:
                mono=reconstruct(dr,primes,dbound,M).reshape(B*2,N)
                z+=A.from_schur(mono).reshape(B,2,N)
                del dr,mono
            if scalar:
                raw=reconstruct(traces[:,:,0,:].reshape(len(primes),-1),primes,bound,M)
                z[:,0]+=A.from_schur(raw.reshape(B,N))
            stats['trace']+=monotonic()-tick
            tick=monotonic()
            directions=[a*L+b for b in range(first,first+width) for a in range(3)]
            for pos in range(0,len(directions),self.tile):
                sink.accept(traces,scalar+pos,directions[pos:pos+self.tile],primes,bound)
            del traces
            stats['switch']+=monotonic()-tick
        del cache
        tick=monotonic()
        z+=sink.finish()
        stats['digit_bytes']=sink.peak_digits
        stats['switch']+=monotonic()-tick


def build(root,**options):
    m=json.loads((Path(root)/'manifest.json').read_text())['m']
    if m>8:
        options.setdefault('group',2)
        options.setdefault('tile',1)
        options.setdefault('width',math.isqrt(m-3))
    return Fused(root,*libraries(options.pop("recover",True)),**options)
