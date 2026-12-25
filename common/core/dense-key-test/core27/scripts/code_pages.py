"""Prefetch already-loaded executable files before the resident timer.
Only ordinary, inode-matched program or shared-library files which already
back executable mappings in this process are read. Never read other data,
and do not change the global cache settings. This is counted as offline I/O.
"""
from pathlib import Path
import os,stat,sys

def prefetch():
    records={}
    for line in Path('/proc/self/maps').read_text().splitlines():
        data=line.split(maxsplit=5)
        if len(data)!=6 or 'x' not in data[1] or not data[5].startswith('/'):continue
        path=Path(data[5])
        if '.so' not in path.name and not path.name.startswith('python'):continue
        records[path]=int(data[4])
    buf=bytearray(1<<19)
    count=size=0
    for path,ino in records.items():
        if not path.is_file():continue
        with path.open('rb',buffering=0) as f:
            meta=os.fstat(f.fileno())
            if meta.st_ino!=ino or not stat.S_ISREG(meta.st_mode):continue
            count+=1
            while True:
                n=f.readinto(buf)
                if n==0:break
                size+=n
    return dict(files=count,bytes=size)


def protect():
    """Keep the existing read-only mappings of this process's loaded
    program and DSOs resident until process exit. No change to system limits.
    Anonymous allocations, inputs, key files and machine-wide caches are
    outside the selection. Run before evaluation, with all workers idle.
    """
    import ctypes,resource
    table=[]
    for line in Path('/proc/self/maps').read_text().splitlines():
        a=line.split(maxsplit=5)
        if len(a)!=6 or not a[5].startswith('/') or a[2]=='':continue
        if 'r' not in a[1] or 'w' in a[1] or int(a[4])==0:continue
        name=Path(a[5]).name
        if '.so' not in name and not name.startswith('python'):continue
        begin,end=map(lambda x:int(x,16),a[0].split('-'))
        table.append((begin,end-begin))
    size=sum(x[1] for x in table)
    limit=resource.getrlimit(resource.RLIMIT_MEMLOCK)[0]
    if not (0<size<512*(1<<20) and (limit<0 or size<=limit)):
        raise RuntimeError('executable residency exceeds available lock quota')
    lock=ctypes.CDLL(None,use_errno=True).mlock
    lock.argtypes=[ctypes.c_void_p,ctypes.c_size_t]
    lock.restype=ctypes.c_int
    for address,n in table:
        if lock(address,n):
            e=ctypes.get_errno()
            raise OSError(e,os.strerror(e))
    return dict(mappings=len(table),requested_bytes=size,
        locked_kib=int(next(x.split()[1] for x in Path('/proc/self/status').read_text().splitlines() if x.startswith('VmLck:'))))

