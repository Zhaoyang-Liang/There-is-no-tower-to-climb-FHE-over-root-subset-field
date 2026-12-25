"""Optimized axis evaluator. Immutable weights/keys on disk; private RNS scratch only."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from time import monotonic
import json,math
import numpy as np
from common import Fused,libraries
from lib import compile_stream,aux_words
from bridge import Sink
from kernels import residues,reconstruct


class AxisSink(Sink):
    def __init__(self,ev,M,B,bound):
        super().__init__(ev,M,B,magnitude=bound if ev.trim_digits else None)
        self.detail=dict(decompose=0,public_rows=0,spectral=0,finalize=0)

    def accept(self,traces,offset,ids,primes,bound):
        t=monotonic()
        ev,A=self.ev,self.ev.A
        count=len(ids)
        if traces.ndim!=4 or traces.shape[:2]!=(len(primes),self.outputs) or traces.shape[3]!=A.n:
            raise ValueError('Wrong moment dimensions')
        if not count or min(ids)<0 or max(ids)>=ev.B.d or self.seen.intersection(ids) or len(set(ids))!=count:
            raise ValueError('Repeated or invalid direction')
        rows=count*self.digits
        digits=np.empty((len(self.primes),rows,self.outputs,A.n),dtype=np.uint64)
        self.peak_digits=max(self.peak_digits,digits.nbytes)
        args=[str(int(x)).encode() for x in (self.M,ev.base,bound)]
        params=(A.m,traces,self.outputs,traces.shape[2],offset,count,
                np.asarray(primes,dtype=np.uint64),len(primes),
                np.asarray(self.primes,dtype=np.uint64),len(self.primes),self.digits,*args,digits)
        pairs=count*self.outputs
        # Independent small task tiles. Never split the CRT or the carry of a coefficient.
        scratch=8*(A.n*(len(primes)+len(self.primes)*self.digits)+A.m**3)
        workers=max(1,min(ev.threads,pairs,(32<<20)//scratch))
        if not ev.split_digits or pairs*A.n*self.digits*len(self.primes)<30000:
            workers=1
        self.detail['digit_workers']=max(self.detail.get('digit_workers',1),workers)
        def decompose(k):
            if getattr(self,'wide',False):
                rc=ev.bridge.two_wide(*params,k*pairs//workers,(k+1)*pairs//workers)
            elif workers==1:
                rc=ev.bridge.to_digits(*params)
            else:
                rc=ev.bridge.to_digits_block(*params,k*pairs//workers,(k+1)*pairs//workers)
            if rc:
                raise ArithmeticError(f'CRT to balanced digit conversion failed ({rc})')
        ev.parallel(decompose,workers)
        self.detail['decompose']+=monotonic()-t
        self.consume(ids,digits)

    def consume(self,ids,digits):
        ev,A=self.ev,self.ev.A
        rows=len(ids)*self.digits
        t=monotonic()
        token=(tuple(ids),self.digits,self.work,tuple(self.primes))
        public=ev.public_rows.get(token)
        if public is None:
            key_rows=[ev.ek[i][j] for i in ids for j in range(self.digits)]
            public=residues(A.normalize(key_rows,self.work),self.primes)
            if ev.public_bytes+public.nbytes<=ev.public_limit:
                public.flags.writeable=False
                ev.public_rows[token]=public
                ev.public_bytes+=public.nbytes
        else:
            ev.public_hits+=1
        self.detail['public_rows']+=monotonic()-t
        t=monotonic()
        def apply(k):
            rc=ev.batch_lib.switch_rows(A.m,self.primes[k],A.schur.kernels[k].omega,public[k],
                       digits[k],rows,self.outputs,self.state[k])
            if rc:
                raise ArithmeticError('Key tile failure')
        ev.parallel(apply,len(self.primes))
        self.detail['spectral']+=monotonic()-t
        self.seen.update(ids)

    def finish(self):
        t=monotonic()
        result=super().finish()
        self.detail['finalize']=monotonic()-t
        return result


class AxisEvaluator(Fused):
    def __init__(self,root,*libs,threads=1,stream=None,schedule='auto',trim_digits=True,tight=True,
                 residue_limit=32<<20,public_limit=0,split_digits=False,**opts):
        super().__init__(root,*libs,**opts)
        if schedule not in ('auto','repeat','bank','slab') or threads<1 or residue_limit<1:
            raise ValueError('Invalid scheduling request')
        self.stream=stream
        self.schedule=schedule
        self.trim_digits=trim_digits
        self.tight=tight
        self.residue_limit=residue_limit
        self.public_limit=public_limit
        self.public_rows={}
        self.public_hits=self.public_bytes=0
        self.threads=threads
        self.split_digits=split_digits
        self.pool=ThreadPoolExecutor(max_workers=threads) if threads>1 else None

    def parallel(self,fun,count):
        if self.pool is None or count<2:
            for j in range(count):fun(j)
        else:
            list(self.pool.map(fun,range(count)))

    def close(self):
        if self.pool is not None:
            self.pool.shutdown()
            self.pool=None

    def trace_bound(self,row_norm,norms,edges,components):
        old=super().trace_bound(row_norm,norms,edges,components)
        if not self.tight:return old
        A=self.A
        maxima=[max(abs(int(t)) for c in pair for t in c) for pair in components]
        sizes=[0]*len(row_norm)
        for block,i,o,sign in edges:
            sizes[o]+=norms[block]*maxima[i]
        # For one alternant monomial, X^j has max row sum <=3 in
        # degrees j<m. The U exponent (at most m+3) folds with norm <=2.
        # After v^b the all-root functional has l1 norm 2m-1, and
        # each of the three removed diagonals has norm <=3m.
        factor=6*3*2*3**4*(11*A.m-1)
        return min(old,factor*max(sizes)*int(A.coefficient_bound//(36*A.schur.coefficient_bound)))

    def trace_and_switch(self,M,primes,bound,weights,components,edges,diagonal,dmap,joint,dbound,z,stats):
        A=self.A
        m,N,d,L,B=A.m,A.n,self.B.d,A.m-3,len(z)
        nw,ni=len(weights),len(components)
        sink=AxisSink(self,M,B,bound)
        chunksize=max(1,min(len(primes),self.residue_limit//(8*N*(nw*d+ni*2))))
        shared_side=(nw-B)*d*N>=aux_words(m)*B
        allowed=self.stream is not None and nw>=B and chunksize==len(primes)
        use_bank=(self.width<L and allowed and
                  (self.schedule=='bank' or (self.schedule=='auto' and (shared_side or
                    aux_words(m)<3*N*(L-self.width)))))
        # If all converted weights cannot coexist, keep only unread projections.
        # This cap covers the trace weight/input residues and retained tails only.
        tail_bytes=8*len(primes)*B*(3*(L-self.width)*N+aux_words(m))
        per_prime=8*N*(nw*d+ni*2)
        slab=(self.schedule in ('slab','auto') and self.stream is not None and nw>=B and
              self.width<L and (self.schedule=='slab' or chunksize<len(primes)) and
              tail_bytes+per_prime<=self.residue_limit)
        tails=None
        if slab:
            chunksize=min(len(primes),(self.residue_limit-tail_bytes)//per_prime)
            use_bank=True
            shared_side=False
            tails=np.empty((len(primes),B,3,L-self.width,N),dtype=np.uint64)
        stats.update(slab=slab,tail_bytes=tail_bytes if slab else 0,trace_primes=len(primes),switch_primes=len(sink.primes),digits=sink.digits,
                     state_bytes=sink.state.nbytes,full_moment_bytes=len(primes)*B*d*N*8,
                     trace_width=self.width,bank=use_bank,side_shared=use_bank and shared_side,
                     residue_block_bytes=chunksize*8*N*(nw*d+ni*2),
                     extra_side_bytes=0 if not use_bank or shared_side else len(primes)*B*aux_words(m)*8,
                     convolution_passes=1 if use_bank else math.ceil(L/self.width),
                     component_bound_bits=bound.bit_length(),modulus_bits=M.bit_length(),
                     trace_kernel=0,trace_convert=0,trace_finish=0)
        traces=None
        cache=None
        extra=np.empty((len(primes),B*aux_words(m)),dtype=np.uint64) if slab else None
        dummy=np.zeros(1,dtype=np.uint64)
        empty=np.zeros((0,4),dtype=np.int32)
        for first in range(0,L,self.width):
            tick=monotonic()
            width=min(self.width,L-first)
            scalar=int(first==0)
            traces=np.empty((len(primes),B,3*width+scalar,N),dtype=np.uint64)
            stats['peak_moment_bytes']=max(stats['peak_moment_bytes'],len(primes)*B*3*width*N*8)
            stats['peak_trace_bytes']=max(stats['peak_trace_bytes'],traces.nbytes)
            if scalar and joint:
                dr=np.empty((len(primes),2*B*N),dtype=np.uint64)
            for start in range(0,len(primes),chunksize):
                ps=primes[start:start+chunksize]
                ts=monotonic()
                if slab and not scalar:
                    def unpack(j):
                        k=start+j
                        rc=self.stream.read_tail(m,ps[j],A.schur.kernels[k].omega,tails[k],extra[k],
                                                 B,self.width,first,width,traces[k])
                        if rc:raise ArithmeticError(('Tail read failed',rc))
                    self.parallel(unpack,len(ps))
                    stats['trace_kernel']+=monotonic()-ts
                    continue
                ww,cc=cache if cache is not None else (residues(weights,ps),residues(components,ps))
                if not slab and chunksize==len(primes) and width<L:
                    cache=ww,cc
                if scalar and joint:
                    dd=residues(diagonal,ps)
                if scalar and use_bank and not slab:
                    # Only overwritten after the final use of the weight rows.
                    extra=ww[:,B*d*N:] if shared_side else np.empty((len(ps),B*aux_words(m)),dtype=np.uint64)
                stats['trace_convert']+=monotonic()-ts
                ts=monotonic()
                def run(j):
                    k=start+j
                    params=(m,ps[j],A.schur.kernels[k].omega,ww[j],nw,cc[j],ni,B,edges,len(edges))
                    if use_bank:
                        if joint and scalar:
                            args=(dd[j],len(diagonal),dmap,len(dmap),dr[k])
                        else:
                            args=(dummy,0,empty,0,dummy)
                        rc=self.stream.run_bank(*params,first,width,traces[k],extra[k],*args)
                    elif scalar and joint:
                        rc=self.lib.trace_direct(*params,width,traces[k],dd[j],len(diagonal),dmap,len(dmap),dr[k])
                    else:
                        rc=self.lib.trace_window(*params,first,width,traces[k])
                    if rc:raise ArithmeticError(('Trace failed',rc))
                self.parallel(run,len(ps))
                if slab:
                    tails[start:start+len(ps)]=ww[:,:B*d*N].reshape(len(ps),B,3,L,N)[:,:,:,self.width:]
                stats['trace_kernel']+=monotonic()-ts
                del ww,cc
                if scalar and joint:
                    del dd
            ts=monotonic()
            if scalar and joint:
                mono=reconstruct(dr,primes,dbound,M).reshape(B*2,N)
                z+=A.from_schur(mono).reshape(B,2,N)
                del dr,mono
            if scalar:
                raw=reconstruct(traces[:,:,0,:].reshape(len(primes),-1),primes,bound,M)
                z[:,0]+=A.from_schur(raw.reshape(B,N))
            stats['trace_finish']+=monotonic()-ts
            stats['trace']+=monotonic()-tick
            tick=monotonic()
            directions=[a*L+b for b in range(first,first+width) for a in range(3)]
            for pos in range(0,len(directions),self.tile):
                sink.accept(traces,scalar+pos,directions[pos:pos+self.tile],primes,bound)
            del traces
            stats['switch']+=monotonic()-tick
        del cache,extra,tails
        tick=monotonic()
        z+=sink.finish()
        stats.update(sink.detail)
        stats['digit_bytes']=sink.peak_digits
        stats['switch']+=monotonic()-tick


def build(root,**opts):
    m=json.loads((Path(root)/'manifest.json').read_text())['m']
    if m>8:
        opts.setdefault('group',2)
        opts.setdefault('tile',1)
        opts.setdefault('width',math.isqrt(m-3))
    return AxisEvaluator(root,*libraries(),stream=compile_stream() if opts.get('width') else None,**opts)
