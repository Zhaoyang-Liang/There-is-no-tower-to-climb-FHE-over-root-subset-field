"""Run axis 2 with both grouped transforms. Isolated from the timing baseline."""
from test_both import both_lib
from native import *

def apply_both(lib,ev,sink,public,buf):
    timers=np.zeros((len(sink.primes),len(fields)),dtype=np.float64)
    def one(j):
        rc=lib.cube_rows(ev.A.m,sink.primes[j],ev.A.schur.kernels[j].omega,public[j],buf[j],sink.digits,sink.outputs,sink.state[j],timers[j],4)
        check(not rc,'paired transforms')
    ev.parallel(one,len(sink.primes))
    return timers.sum(axis=0)


