"""F2 sharded only by complete outputs. All directions are accumulated before P-division."""
from kernels129 import *
from engine import AxisSink
from native import fields
from axis import ResourceSampler
import socket
groups129=[[0,1],[2,3],[4,5],[6],[7]]
def tiled_join(op,g,scale,stat,limit=None):
    ev=op.ev;A=ev.A;M=g.M;nout=len(g.labels)
    order=[i*(A.m-3)+j for j in range(A.m-3) for i in range(3)]
    sink=AxisSink(ev,M,nout,g.bound)
    primes=np.asarray(sink.primes,np.uint64);ips=np.asarray(g.ps,np.uint64)
    L=sink.digits
    args=[str(x).encode() for x in (M,ev.base,g.bound)]
    counters=Counter();tt=np.zeros(len(fields))
    width=max(1,(ev.threads+nout-1)//nout)
    stat.update(width=width,digits=L,primes=len(primes),directions=len(order))
    for first in range(0,limit or len(order),width):
        t=monotonic();ids=order[first:min(first+width,limit or len(order))]
        count=len(ids);n=count*nout
        buf=np.empty((len(primes),count*L,nout,A.n),np.uint64)
        def digit(k):
            rc=ev.bridge.to_digits_block(A.m,g.moments,nout,g.moments.shape[2],first+1,count,ips,len(ips),primes,len(primes),L,*args,buf,k,k+1)
            check(not rc,'decompose '+str(rc))
        ev.parallel(digit,n)
        t1=monotonic()
        keys=[op.load(ev.ek[key],L,sink.work,sink.primes,ev.parallel) for key in ids]
        pub=np.concatenate([a.reshape(len(primes),-1) for a in keys],axis=1) if count>1 else keys[0]
        del keys
        t2=monotonic()
        times=np.zeros((len(primes),len(fields)),np.float64)
        def switch(j):
            rc=op.library.cube_rows(A.m,sink.primes[j],A.schur.kernels[j].omega,pub[j],buf[j],count*L,nout,sink.state[j],times[j],4)
            check(not rc,'frequency sum')
        ev.parallel(switch,len(primes))
        tt+=times.sum(axis=0);sink.seen.update(ids)
        del pub,buf
        counters.update(digits_s=t1-t,public_s=t2-t1,spectral_s=monotonic()-t2)
        if A.m==64 and (first+count)%24<width:print('directions',first+count,dict(counters),flush=True)
    stat.update(counters,thread_s=dict(zip(fields,tt)))
    if limit:return sink.state
    t=monotonic()
    z=A.normalize(g.z+sink.finish(),M)
    result={j:ev.rescale(runner.Cipher(x,y,M),scale) for j,(x,y) in zip(g.labels,z)}
    stat['finish_s']=monotonic()-t
    return result
def part129(op,v,labels,stat,layer=1):
    ev=op.ev;dr='forward';ev.layer_id=dr,layer
    entries=[e for e in ev.cfg['stages'][dr][layer] if e['output'] in labels]
    t=monotonic()
    op.plan.begin(v)
    try:g=capture124(ev,v,entries,labels,layer)
    finally:cache=op.plan.end()
    stat.update(trace_s=monotonic()-t,trace=g.detail,inputs=cache)
    print('trace ready',stat['trace_s'],flush=True)
    return tiled_join(op,g,runner.weight_scale(ev.cfg,dr,layer),stat)


