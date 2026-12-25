"""Prepare public factors only once per level, outside the online interval."""
import ctypes as c,numpy as np
def prepare(b):
    assert b.short
    L=b.L;v=c.c_void_p;i=c.c_int
    L.batch_switch_nested.argtypes=[i]*7+[v]*9
    L.compile_weights.argtypes=[i]*3+[v]*5
    b.weights={};size=0
    for item in b.op.joined.plans.values():
        p=np.asarray(item.ps,np.uint64);w=np.asarray(item.ws,np.uint64)
        mu=np.array([item.mult%q for q in item.ps],np.uint64)
        h=item.count
        out=np.empty((h,b.F),np.uint64)
        inv=(c.c_void_p*h)(*(b.sp.inv[q].ctypes.data for q in item.ps[:h]))
        assert not L.compile_weights(len(p),h,b.workers,p.ctypes.data,w.ctypes.data,inv,mu.ctypes.data,out.ctypes.data)
        b.weights[item.m]=out
        size+=out.nbytes
    b.op.stats['hold_factor_bytes']=size
