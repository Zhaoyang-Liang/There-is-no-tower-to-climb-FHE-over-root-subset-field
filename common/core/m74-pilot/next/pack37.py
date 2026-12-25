"""Pack the public tables for the two residual coordinates. Run once outside the measured interval."""
import ctypes as c
def pack(engine):
    lib=engine.composed.lib
    lib.fc_tail_pack.argtypes=[c.c_void_p]
    comp=engine.composed
    assert comp.short<len(comp.ps) and not hasattr(comp,'cached')
    jobs=[]
    for obj in (comp,comp.entry,engine.return_comp,engine.return_comp.last):
        w=obj.weights
        assert w.shape[2:]==(4,10,74,2632,6)
        for r in range(len(w)):
            stop=len(obj.ps)
            if obj is comp and (r==0 or r==3):stop=obj.short
            jobs.extend(w[r,j].ctypes.data for j in range(stop))
    assert len(jobs)==len(set(jobs))
    def run(i):assert lib.fc_tail_pack(jobs[i])==0
    comp.ev.parallel(run,len(jobs))
    return len(jobs)
