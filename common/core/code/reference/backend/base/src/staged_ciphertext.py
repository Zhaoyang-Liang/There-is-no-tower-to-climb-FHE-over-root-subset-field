"""General k=3 staged transform circuit using legal A/B trace blocks.

This is a dense diagnostic compiler/evaluator, not fast integer arithmetic.
Every ciphertext remains a pair over A. No evaluator operation receives s.
"""
import time
from pathlib import Path
from cipher_checkpoints import cached_call
from concurrent.futures import as_completed
import numpy as np
import mpmath as mp
from staged_exterior import StagedExterior
from edge_compiler import packed_stage_blocks,real_blocks,EdgeCompiler
from diagnostic_bootstrap import Cipher,evalmod_worker


def linear_output_worker(payload):
    import diagnostic_bootstrap as db
    ev=db._WORKER_EVALUATOR
    if ev is None:raise RuntimeError('Worker has no public evaluator')
    inputs,weights=payload;previous=ev.counts.copy();cpu=time.process_time()
    raw,_=ev.linear_weights_raw(inputs,weights);out=ev.rescale(raw)
    return out,{k:ev.counts[k]-previous[k] for k in previous},time.process_time()-cpu


def linear_partial_worker(payload):
    import diagnostic_bootstrap as db
    ev=db._WORKER_EVALUATOR;start=time.process_time()
    raw,total=ev.linear_weights_partial(*payload)
    return raw,total,time.process_time()-start


def linear_finalize_worker(payload):
    import diagnostic_bootstrap as db
    ev=db._WORKER_EVALUATOR;previous=ev.counts.copy();start=time.process_time()
    out=ev.rescale(ev.linear_weights_finalize(*payload))
    return out,{k:ev.counts[k]-previous[k] for k in previous},time.process_time()-start


def apply_stage_block_parallel(ev,blocks,inputs,pool):
    """Parallel partial products, one aggregated key switch per output.

    Drain futures as they finish to avoid retaining every d*N partial tensor.
    """
    P=min(c.modulus for c in inputs);nout=max(o for o,i in blocks)+1
    merged={};cpu=0.;pending={}
    for (o,i),w in blocks.items():
        pending[pool.submit(linear_partial_worker,([inputs[i]],[w]))]=o
    for future in as_completed(pending):
        o=pending.pop(future);raw,total,elapsed=future.result();cpu+=elapsed
        if o not in merged:merged[o]=(raw,total)
        else:
            old,acc=merged[o]
            merged[o]=(Cipher(ev.A.normalize(old.c0+raw.c0,P),ev.A.normalize(old.c1+raw.c1,P),P),
                       ev.A.normalize(acc+total,P))
    finals={pool.submit(linear_finalize_worker,value):o for o,value in merged.items()}
    merged.clear();outputs=[None]*nout
    for future in as_completed(finals):
        o=finals.pop(future);out,counts,elapsed=future.result();outputs[o]=out;cpu+=elapsed
        for key,value in counts.items():ev.counts[key]+=value
    for o in range(nout):
        if outputs[o] is None:outputs[o]=Cipher(np.zeros(ev.A.n,dtype=object),np.zeros(ev.A.n,dtype=object),P//ev.q)
    return outputs,cpu


def transform_circuit(A,W,conjugate,roots,direction):
    """Return 3 stages of legal matrices, fusing endpoint diagonal/packing."""
    if direction not in ('forward','backward'):raise ValueError(direction)
    m,N=A.m,A.n;plan=StagedExterior(m,3)
    V=mp.matrix([[z**j/mp.sqrt(m) for j in range(m)] for z in roots])
    U=V**-1 if direction=='forward' else V
    delta=[mp.fprod(roots[S[j]]-roots[S[i]] for i in range(3) for j in range(i+1,3))
           /mp.sqrt(m)**3 for S in A.subsets]
    I=[mp.j if j<conjugate[j] else -mp.j for j in range(N)]
    stages=[]
    def row(G,d):return mp.matrix([[d[i]*G[i,j] for j in range(N)] for i in range(N)])
    def col(G,d):return mp.matrix([[G[i,j]*d[j] for j in range(N)] for i in range(N)])
    for a in range(3):
        raw=packed_stage_blocks(plan,U,a);blocks={}
        def add(ol,il,G):
            if not any(G):return
            key=(ol,il);blocks[key]=blocks.get(key,mp.zeros(N))+G
        for (ol,il),G in raw.items():
            G=mp.matrix(G.tolist())
            if direction=='forward' and a==0:G=col(G,delta)
            if direction=='backward' and a==2:G=row(G,[1/d for d in delta])
            gp,gm=real_blocks(G,conjugate)
            if direction=='forward' and a==0:
                add(2*ol,0,gp);add(2*ol+1,0,gm)
            elif direction=='forward' and a==2:
                add(0,2*il,gp+row(gm,I));add(0,2*il+1,-gm+row(gp,I))
                add(1,2*il,gp-row(gm,I));add(1,2*il+1,-gm-row(gp,I))
            elif direction=='backward' and a==0:
                add(2*ol,0,(gp+col(gm,I))/2);add(2*ol,1,(gp-col(gm,I))/2)
                add(2*ol+1,0,(gm-col(gp,I))/2);add(2*ol+1,1,(gm+col(gp,I))/2)
            elif direction=='backward' and a==2:
                add(0,2*il,gp);add(0,2*il+1,-gm)
            else:
                add(2*ol,2*il,gp);add(2*ol,2*il+1,-gm)
                add(2*ol+1,2*il,gm);add(2*ol+1,2*il+1,gp)
        stages.append(blocks)
    return stages


def apply_public(stages,inputs):
    for blocks in stages:
        outputs=[mp.zeros(inputs[0].rows,inputs[0].cols) for _ in range(max(o for o,i in blocks)+1)]
        for (o,i),G in blocks.items():outputs[o]+=G*inputs[i]
        inputs=outputs
    return inputs


def compile_circuit(compiler,stages):
    compiled=[];audits=[]
    for a,blocks in enumerate(stages):
        weights={};worst=0.;start=time.perf_counter()
        for key,G in blocks.items():
            weights[key],audit=compiler.compile(G)
            worst=max(worst,audit['rounding_matrix_infinity'])
        compiled.append(weights)
        audits.append(dict(stage=a,blocks=len(blocks),max_block_rounding_error=worst,
                           compile_seconds=time.perf_counter()-start))
        print('compiled stage',a,audits[-1],flush=True)
    return compiled,audits


def apply_ciphertext(ev,stages,inputs,pool=None,checkpoint_dir=None):
    measurements=[]
    for a,blocks in enumerate(stages):
        start=time.perf_counter();outputs=[];pending=[];worker_cpu=0.
        nout=max(o for o,i in blocks)+1
        partial_bytes=ev.B.d*ev.A.n*(48+(inputs[0].modulus.bit_length()+7)//8)
        workers=getattr(ev,'parallel_workers',1)
        partial_fits=partial_bytes*(nout+workers+2)<=getattr(ev,'partial_memory_budget',1<<30)
        if checkpoint_dir is None and pool is not None and getattr(ev,'parallel_blocks',False) and nout<workers and partial_fits:
            inputs,worker_cpu=apply_stage_block_parallel(ev,blocks,inputs,pool)
            measurements.append(dict(stage=a,outputs=len(inputs),seconds=time.perf_counter()-start,
                worker_function_cpu_seconds=worker_cpu,parallelization='blocks then aggregated key switch'))
            print('evaluated stage',a,measurements[-1],flush=True)
            continue
        for o in range(max(o for o,i in blocks)+1):
            selected=[(i,w) for (ol,i),w in blocks.items() if ol==o]
            if selected:
                payload=([inputs[i] for i,w in selected],[w for i,w in selected])
                cache=None if checkpoint_dir is None else str(Path(checkpoint_dir)/('stage-%d-output-%d.pkl'%(a,o)))
                if pool is None and cache is None:
                    raw,_=ev.linear_weights_raw(*payload);outputs.append(ev.rescale(raw))
                elif pool is None:
                    from diagnostic_bootstrap import set_worker_evaluator
                    set_worker_evaluator(ev,mp.mp.dps);previous=ev.counts.copy()
                    out,counts,cpu=cached_call(linear_output_worker,payload,cache)
                    outputs.append(out);worker_cpu+=cpu
                    for key,value in counts.items():ev.counts[key]=previous[key]+value
                else:
                    pending.append((o,pool.submit(cached_call,linear_output_worker,payload,cache)))
                    outputs.append(None)
            else:
                outputs.append(Cipher(np.zeros(ev.A.n,dtype=object),np.zeros(ev.A.n,dtype=object),
                                      inputs[0].modulus//ev.q))
        for o,future in pending:
            outputs[o],counts,cpu=future.result();worker_cpu+=cpu
            for key,value in counts.items():ev.counts[key]+=value
        inputs=outputs
        measurements.append(dict(stage=a,outputs=len(outputs),seconds=time.perf_counter()-start,
                                 worker_function_cpu_seconds=worker_cpu))
        print('evaluated stage',a,measurements[-1],flush=True)
    return inputs,measurements


def staged_refresh(ev,c,Q,forward,backward,doublings,dc,da,pool=None,checkpoint_dir=None):
    part=lambda name:None if checkpoint_dir is None else str(Path(checkpoint_dir)/name)
    raised=Cipher(c.c0.copy(),c.c1.copy(),Q)
    packed,ft=apply_ciphertext(ev,forward,[raised],pool,part('forward'))
    start=time.perf_counter();eval_cpu=0.
    if pool is None and checkpoint_dir is None:reduced=[ev.evalmod(x,doublings,dc,da) for x in packed]
    elif pool is None:
        from diagnostic_bootstrap import set_worker_evaluator
        set_worker_evaluator(ev,mp.mp.dps);reduced=[]
        for i,x in enumerate(packed):
            previous=ev.counts.copy()
            out,cpu,counts=cached_call(evalmod_worker,(x,doublings,dc,da),
                                     str(Path(checkpoint_dir)/('evalmod-%d.pkl'%i)))
            reduced.append(out);eval_cpu+=cpu
            for key,value in counts.items():ev.counts[key]=previous[key]+value
    else:
        futures=[pool.submit(cached_call,evalmod_worker,(x,doublings,dc,da),
                 None if checkpoint_dir is None else str(Path(checkpoint_dir)/('evalmod-%d.pkl'%i)))
                 for i,x in enumerate(packed)]
        records=[f.result() for f in futures];reduced=[r[0] for r in records]
        eval_cpu=sum(r[1] for r in records)
        for _,_,counts in records:
            for key,value in counts.items():ev.counts[key]+=value
    evaltime=time.perf_counter()-start
    outputs,bt=apply_ciphertext(ev,backward,reduced,pool,part('backward'));out=outputs[0]
    return ev.reduce(out,ev.q**2),dict(forward=ft,evalmod_seconds=evaltime,
        evalmod_worker_function_cpu_seconds=eval_cpu,backward=bt),dict(
        packed=packed,reduced=reduced,before_final_modreduce=out)
