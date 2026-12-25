"""Read-only, in-process cache of public m=74 evaluation key rows."""
import ctypes as ct, hashlib, json, os, resource, stat
from pathlib import Path
from collections import Counter
import numpy as np
import run as pilot
import keymake as source
from maps10 import checkmem, watch, parallel
from expand import expand
HERE=Path('next/cache10')
N=source.n
WIDTH=source.width
SIZE=N*WIDTH
COUNT=source.count
assert (N,WIDTH,COUNT,source.rows)==(64824,216,213,4)
assert json.loads((source.p/'results/keygen.json').read_text())['tag']==source.tag
assert __debug__
def publish(name,data):
    target=HERE/'results'/(name+'.json')
    assert not target.exists()
    tmp=target.with_suffix('.draft')
    tmp.write_text(json.dumps(data,indent=2,allow_nan=False))
    tmp.replace(target)
def memory_sample(event):
    def get(path,names):
        return {line.split(':')[0]:int(line.split()[1]) for line in Path(path).read_text().splitlines() if line.split(':')[0] in names}
    s=get('/proc/self/status',('VmRSS','VmHWM','RssAnon','RssFile','RssShmem','VmSwap','Threads'))
    m=get('/proc/meminfo',('MemTotal','MemAvailable','Shmem','SwapTotal'))
    return dict(event=event,**s,**m)
class Store:
    def __init__(self):
        self.identity=(source.tag,source.W,source.width,source.n,source.count,source.storage)
        self.q=np.frombuffer(source.W.to_bytes(WIDTH,'little'),np.uint8)
        self.fill=ct.CDLL(str(HERE/'bin/libpublic.so')).public_mask
        self.fill.argtypes=[ct.c_void_p]*3+[ct.c_int]*2
        self.fill.restype=ct.c_int
        self.blocks={}
        self.stats=Counter()
        self.calls=[]
        self.sealed=False
        self.key_ids={}
    def one(self,i,k):
        if self.sealed and i!=COUNT:
            raise RuntimeError('attempted to re-expand a cached trace key')
        assert 0<=i<=COUNT and 0<=k<4
        file=source.filename(i,k)
        st=file.stat()
        assert stat.S_ISREG(st.st_mode) and st.st_size==SIZE+64
        raw=np.memmap(file,mode='r',dtype=np.uint8,shape=(SIZE+64,))
        if not hashlib.sha256(memoryview(raw)[:-32]).digest()==raw[-32:].tobytes():
            raise ValueError('public row checksum failed')
        b=np.asarray(raw[32:-32])
        a=np.empty(SIZE,np.uint8)
        if self.fill(raw.ctypes.data,self.q.ctypes.data,a.ctypes.data,WIDTH,N)!=0:
            raise ArithmeticError('public mask expansion failed')
        a.flags.writeable=False
        assert not b.flags.writeable and b.nbytes==a.nbytes==SIZE
        return b,a
    def load(self):
        assert not self.sealed and not self.blocks
        soft,_=resource.getrlimit(resource.RLIMIT_NOFILE)
        if soft>=0 and soft-len(os.listdir('/proc/self/fd'))<4*COUNT+64:
            raise RuntimeError('Insufficient file descriptors for read-only mappings')
        for k in range(4):
            checkmem(COUNT*SIZE+512*1024**2)
            with watch('Setup','map_and_expand','offline',digit=k):
                pairs=parallel(lambda i:self.one(i,k),COUNT)
                self.blocks[k]=tuple(x for pair in pairs for x in pair)
                self.key_ids[k]=tuple(x.ctypes.data for x in self.blocks[k])
                self.stats['expanded_batches']+=1
                self.stats['expanded_trace_rows']+=COUNT
        self.sealed=True
    def get(self,k):
        assert self.sealed and self.identity==(source.tag,source.W,source.width,source.n,source.count,source.storage)
        data=self.blocks[k]
        assert self.key_ids[k]==tuple(x.ctypes.data for x in data)
        assert len(data)==2*COUNT and all(v.size==SIZE and not v.flags.writeable for v in data)
        self.calls.append(k)
        return data
    def active(self):
        # Gauges describe current allocation. Repeated observations are idempotent.
        return dict(self.stats,
                    resident_mask_bytes=sum(a.nbytes for v in self.blocks.values() for a in v[1::2]),
                    existing_mapped_payload_bytes=sum(a.nbytes for v in self.blocks.values() for a in v[0::2]))
    def relinearization(self):
        return np.concatenate([x for k in range(4) for x in self.one(COUNT,k)])
def check():
    import run, maps10
    s=Store()
    tests=[]
    for i,k in ((0,0),(90,1),(212,2),(213,3)):
        b,a=s.one(i,k)
        prev=expand(i,k)
        assert np.array_equal(prev[:SIZE],b) and np.array_equal(prev[SIZE:],a)
        tests.append(dict(idx=i,digit=k,bytes=prev.nbytes,mismatches=0))
        print('matching bytes',i,k,prev.nbytes,flush=True)
    projection=[]
    for name,p in [('front',maps10.common().projection),('return',maps10.backward(False).projection),('last',maps10.backward(True).projection)]:
        assert p.wire
        ref=p.keys([prev],2*N,WIDTH)
        now=p.keys([b,a],N,WIDTH)
        assert np.array_equal(ref,now)
        projection.append(dict(label=name,residues=ref.size,mismatches=0))
        print('matching projections',name,ref.shape,flush=True)
    publish('selftest',dict(tests=tests,projection=projection))
if __name__=='__main__':check()

