"""Isolated proof of concept. Keep small trace groups but widen the key switch.
No edits or writes to the reference bundle. Only the unmerged direct branch.
"""
from axis import *
from kernels import residues,reconstruct
from engine import AxisSink
from types import SimpleNamespace

class Captured(Exception):
    """Return before the original runner rescales an incomplete ciphertext."""

def capture(ev,inputs,entries,labels,divisor,stage):
    # Invoke the unchanged weight loader, row norm and trace bound code.
    def trace(M,primes,bound,weights,components,edges,diagonal,dmap,joint,dbound,z,stats):
        check(joint or not dmap,'direct term already computed')
        A=ev.A
        N,d,g=A.n,ev.B.d,len(labels)
        # Avoid materialising bytes for all high-dimensional weights at once.
        nt=len(primes)
        trace_bytes=8*nt*g*(1+d)*N
        estimate=8*nt*N*(d*len(weights)+len(diagonal)+2*len(components)+2*g)
        if A.m==64:
            import psutil
            rss=psutil.Process().memory_info().rss
            check(rss+estimate+trace_bytes+3*2**30 < ev.budget,'trace memory guard')
            print('trace plan',labels,len(weights),'CRT',nt,'bits',bound.bit_length(),'RSS',rss,'extra',estimate+trace_bytes,flush=True)
        ws=np.empty((nt,len(weights),d*N),dtype=np.uint64)
        for i,block in enumerate(weights):ws[:,i,:]=residues(block,primes)
        dd=residues(diagonal,primes) if joint else np.zeros((nt,1),dtype=np.uint64)
        if not joint:dmap=np.empty((0,4),dtype=np.int32)
        if hasattr(ev,'inputs122'):
            cc,keep_alive=ev.inputs122.prepare(components,primes)
        else:cc=residues(components,primes)
        moments=np.empty((len(primes),g,1+d,N),dtype=np.uint64)
        dr=np.empty((len(primes),2*g*N),dtype=np.uint64)
        def one(j):
            p=primes[j]
            rc=ev.joint_lib.joint_layer(A.m,p,A.schur.kernels[j].omega,ws[j],len(weights),0,
                cc[j],len(components),g,edges,len(edges),moments[j],dd[j],len(diagonal),
                dmap,len(dmap),ev.ks_special_prime%p,dr[j],0,1)
            check(rc==0,'trace kernel')
        ev.parallel(one,len(primes))
        if joint:z+=A.from_schur(reconstruct(dr,primes,dbound,M).reshape(2*g,N)).reshape(g,2,N)
        z[:,0]+=A.from_schur(reconstruct(moments[:,:,0,:].reshape(len(primes),-1),primes,bound,M).reshape(g,N))
        raise Captured(SimpleNamespace(z=z,labels=labels,M=M,ps=primes,edges=len(edges),unique=len(weights),bound=bound,moments=moments))
    check('trace_and_switch' not in vars(ev),'cannot override custom trace')
    ev.trace_and_switch=trace
    try:
        ev.batch(inputs,entries,labels,divisor,None,stage)
    except Captured as hit:
        return hit.args[0]
    finally:
        del ev.trace_and_switch
    raise RuntimeError('empty trace or incompatible planner')

class CollectDigits:
    # Only a single direction lives here. Use each trace group's actual CRT base.
    def __init__(self,sink,g,dest):
        self.ev=sink.ev
        self.primes=sink.primes
        self.outputs=g
        self.digits=sink.digits
        self.M=sink.M
        self.seen=set()
        self.detail={'decompose':0}
        self.peak_digits=0
        self.dest=dest
    def consume(self,ids,digits):
        check(digits.shape==self.dest.shape,'digit shape')
        self.dest[:]=digits

