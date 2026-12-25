"""EvalMod-only LRU and a bounded streaming path, both retaining all rows in the batch."""
from init122 import *
class Square:
    def __init__(self,ev,limit=None,loader=None):
        self.ev=ev
        self.limit=min(ev.budget//5,2048*MiB) if limit is None else min(limit,ev.budget//5)
        self.loader=loader
        self.cache=OrderedDict()
        self.bytes=0
        self.stats=Counter()
    def clear(self):
        self.cache.clear()
        self.bytes=0

    def __call__(self,rows,M):
        ev=self.ev
        A,P,D=ev.A,ev.ks_special_prime,ev.base
        k=len(rows)
        check(k>0 and D%2 and P%2 and np.shape(rows)==(k,A.n),'invalid relinearization')
        l=0
        while D**l<M:l+=1
        W=M*P
        check(l>0 and l<=len(ev.sq) and int(ev.sq.metadata['modulus'])%W==0,'square rows')
        bound=384*A.n*6*(D//2)*(W//2)*l
        ps=ensure_primes(A,bound)
        f=comb(2*A.m,3)
        per=l*2*f*8
        key=(str(ev.sq.path),W,D,l,tuple(ps))
        self.stats['calls']+=1
        self.stats['lanes']+=k
        self.stats['would_bypass_64MiB']+=int(per*len(ps)>64*MiB)
        self.stats['max_spectrum']=max(self.stats['max_spectrum'],per*len(ps))
        check(per<=max(self.limit,ev.budget//8),'too little for a single prime')
        x=A.normalize(rows,M)
        out=[]
        for _ in range(l):
            x,r=divmod_array(x,D)
            out.append(r)
        check(not np.any(x),'unconsumed carry')
        digits=residues(ev.schur(np.asarray(out,dtype=object)),ps)
        result=np.empty((len(ps),2*k*A.n),dtype=np.uint64)
        tile=max(1,min(len(ps),self.limit//per))
        keys=None
        if key not in self.cache:
            while self.cache and self.bytes+tile*per>self.limit:
                self.bytes-=self.cache.popitem(last=False)[1].nbytes
            self.stats['miss']+=1
            if self.loader is None:
                keys=residues(A.normalize([ev.sq[i] for i in range(l)],W),ps)
            else:
                keys=self.loader(ev.sq,l,W,ps,ev.parallel)
        else:
            self.stats['hit']+=1
            self.cache.move_to_end(key)
        for s in range(0,len(ps),tile):
            stop=min(s+tile,len(ps))
            spec=self.cache.get(key)
            if spec is None:
                spec=np.empty((stop-s,l,2,f),dtype=np.uint64)
                def prepare(t):
                    j=t+s
                    check(not ev.cache.lib.prepare_public(A.m,ps[j],A.schur.kernels[j].omega,keys[j],l,spec[t]),'square spectrum')
                ev.parallel(prepare,stop-s)
                if spec.nbytes<=self.limit and tile==len(ps):
                    self.cache[key]=spec
                    self.bytes+=spec.nbytes
                    self.stats['peak_bytes']=max(self.stats['peak_bytes'],self.bytes)
                else:self.stats['streamed_tiles']+=1
            # Keep the global kernel index j even if a tile starts at a nonzero prime.
            def apply(t):
                j=s+t
                p=np.array([ps[j]],np.uint64)
                w=np.array([A.schur.kernels[j].omega],np.uint64)
                check(not ev.fast.switch_block(A.m,p,w,1,spec[t],digits[j],l,k,result[j],1),'switch tile')
            ev.parallel(apply,stop-s)
            del spec
        ev.counts['keyswitch_rows']+=l*sum(bool(np.any(row)) for row in rows)
        z=reconstruct(result,ps,bound,W).reshape(2*k,A.n)
        z=A.normalize(A.from_schur(z),W).reshape(k,2,A.n)
        return A.normalize((2*z+P)//(2*P),M)

def divmod_array(x,D):
    y=x+D//2
    return y//D,y%D-D//2


