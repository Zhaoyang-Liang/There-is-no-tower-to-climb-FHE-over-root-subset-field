"""Optional last-use eviction. A changed schedule falls back to normal LRU.
A planned eviction can never change the identity used to retrieve an entry."""
from twin122 import *
from base123 import evaluator
from resource import getrusage,RUSAGE_SELF
class Lifetime(Square):
    def __init__(self,ev,loader,bits,cap=3<<30):
        super().__init__(ev,limit=cap,loader=loader)
        self.remaining=list(bits);self.enabled=True
    def __call__(self,rows,M):
        bits=int(M).bit_length()
        if self.enabled and (not self.remaining or self.remaining.pop(0)!=bits):
            self.enabled=False;self.stats['schedule_fallback']+=1
        z=super().__call__(rows,M)
        if self.enabled and bits not in self.remaining:
            W=M*self.ev.ks_special_prime
            for key in list(self.cache):
                if key[1]==W:
                    self.bytes-=self.cache.pop(key).nbytes
                    self.stats['last_use_evict']+=1
        return z


