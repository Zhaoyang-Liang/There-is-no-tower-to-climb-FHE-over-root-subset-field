"""Check actual resource ceilings. No probe allocates a large test array."""
import os,sys,math
from pathlib import Path
MiB=1<<20

def readnum(p):
    try:return int(Path(p).read_text().strip())
    except (OSError,ValueError):return None

def job_limits():
    opts={}
    try:
        import psutil
        opts['available']=int(psutil.virtual_memory().available)
    except (ImportError,OSError):
        if Path('/proc/meminfo').exists():
            for row in Path('/proc/meminfo').read_text().splitlines():
                if row.startswith('MemAvailable:'):opts['available']=int(row.split()[1])*1024
    cpu=[os.cpu_count() or 1]
    if hasattr(os,'sched_getaffinity'):cpu.append(len(os.sched_getaffinity(0)))
    def val(name):
        try:return max(0,int(os.environ.get(name,'0')))
        except ValueError:return 0
    task=val('SLURM_CPUS_PER_TASK')
    if task:cpu.append(task)
    elif os.getenv('SLURM_JOB_ID'):cpu.append(1)
    if sys.platform=='linux':
        cg=Path('/sys/fs/cgroup')
        try:
            paths=Path('/proc/self/cgroup').read_text().splitlines()
        except OSError:paths=[]
        roots={cg}
        for line in paths:
            _,sub,rel=line.split(':',2)
            if sub not in ('','memory'):continue
            base=cg if not sub else cg/'memory'
            child=base/rel.lstrip('/')
            if '..' in child.parts:continue
            while child==base or base in child.parents:
                roots.add(child)
                if child==base:break
                child=child.parent
        for root in roots:
            for cap,used in [('memory.max','memory.current'),('memory.high','memory.current'),
                             ('memory.limit_in_bytes','memory.usage_in_bytes')]:
                limit,live=readnum(root/cap),readnum(root/used)
                if limit is not None and live is not None:
                    opts['cgroup']=min(opts.get('cgroup',1<<63),max(0,limit-live))
            try:
                quota,period=(root/'cpu.max').read_text().split()
                cpu.append(max(1,math.ceil(int(quota)/int(period))))
            except (ValueError,OSError,ZeroDivisionError):pass
    per=val('SLURM_MEM_PER_CPU')
    limit=val('SLURM_MEM_PER_NODE') or per*(task or 1)
    if limit:
        try:
            import psutil
            rss=psutil.Process().memory_info().rss
        except (ImportError,OSError):
            import resource
            rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform=='darwin' else 1024)
        opts['slurm']=max(0,limit*MiB-rss)
    if sys.platform=='darwin':opts['local_ceiling']=512*MiB
    return min(cpu),opts

def choose(threads=None,budget=None):
    num,limits=job_limits()
    # Keep a quarter of measured free memory for the caller and native scratch.
    cap=int(.75*min(limits.values(),default=256*MiB))
    if budget is not None:cap=min(cap,int(budget))
    if threads is not None and threads<1:raise ValueError('threads')
    n=min(num,threads or (8 if sys.platform=='darwin' else 12))
    if cap<16*MiB:raise MemoryError('Too little free memory for the evaluator')
    return n,cap,limits

def layout(m,nt,nk,ni,no,nw,nd,digits,tile,threads):
    n=math.comb(m,3)
    d=3*(m-3)
    vol=math.comb(2*m,2)*2*m
    freq=math.comb(2*m,3)
    return dict(roots=8*nt*n*nw*d,inputs=8*max(nt,nk)*n*(ni*2+nd),
        moments=8*nt*no*(d+1)*n,state=8*nk*2*no*freq,
        tile=8*nk*min(tile,d)*digits*(no+2)*n,
        scratch=8*threads*((2*ni+2*no+3)*vol+no*16*m**3+2*(2*m)**3+2*freq),
        trace_cache=8*nt*nw*(m-2)*vol,key_cache=8*nk*2*d*digits*freq)

def work_bytes(sizes):
    return sum(v for k,v in sizes.items() if not k.endswith('cache'))

def schedule(m,nt,nk,ni,no,nw,nd,digits,tile,width,threads,free,*,allow_full=True):
    """Plan native buffers before creating them. free excludes retained public data.
    Give a full residue batch priority over filling speculative caches.
    """
    n=math.comb(m,3)
    L=m-3
    d=3*L
    if not (1<=width<=L and min(nt,nk,ni,no,nw,digits,tile,threads)>0):
        raise ValueError('Invalid planning dimensions')
    sizes=layout(m,nt,nk,ni,no,nw,nd,digits,tile,threads)
    allbytes=work_bytes(sizes)
    # Only weights+inputs and their unconsumed projections count toward the residue limit.
    per=8*n*(nw*d+2*ni)
    tail=8*nt*no*(3*(L-width)*n+2*m**3+m*(m-1)*L)
    extra=0 if (nw-no)*d*n>=no*(2*m**3+m*(m-1)*L) else 8*nt*no*(2*m**3+m*(m-1)*L)
    # Separate diagonal and input are charged conservatively, even in windowed mode.
    fixed=sizes['state']+sizes['tile']+sizes['scratch']+8*nt*n*(nd+2*no)
    if allow_full and allbytes<=free:
        return dict(mode='full',active=allbytes,residue=per*nt,primes=nt,full_bytes=allbytes)
    for w in range(width,0,-1):
        left=free-fixed-8*nt*n*no*(3*w+1)
        if left<per:continue
        if per*nt+extra<=left and nw>=no and w<L:
            return dict(mode='bank',active=free-left+per*nt+extra,residue=left,width=w,primes=nt,full_bytes=allbytes)
        tail=8*nt*no*(3*(L-w)*n+2*m**3+m*(m-1)*L)
        if tail+per<=left and nw>=no and w<L:
            batch=min(nt,(left-tail)//per)
            return dict(mode='slab',active=free-left+tail+batch*per,residue=left,width=w,primes=batch,full_bytes=allbytes)
    # Last resort when no retained tail fits.
    for w in range(width,0,-1):
        left=free-fixed-8*nt*n*no*(3*w+1)
        if left>=per:
            batch=min(nt,left//per)
            return dict(mode='repeat',active=free-left+batch*per,residue=left,width=w,primes=batch,full_bytes=allbytes)
    return dict(mode='smaller_group',full_bytes=allbytes)
