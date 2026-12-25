"""Serial VM queue with atomic, per-attempt commits. Only active/ is disposable."""
from pathlib import Path
import os,sys,signal,subprocess,time,statistics,shutil,hashlib,json,csv,datetime,traceback,fcntl
F=Path(__file__).resolve().parent.parent
S=F/'src';W=F/'active';out=F/'results';summary=F/'summary'
cases=['std15','rs64','fit16','wide16','rs74','j850','ck10','rs10']
queue=[(c,i) for c in cases for i in range(1,11)]
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def read(p):return json.loads(p.read_text())
def dump(p,x):
    t=p.with_suffix('.new')
    with t.open('w') as f:
        json.dump(x,f,indent=2,allow_nan=False);f.flush();os.fsync(f.fileno())
    t.replace(p)
def table(p,rows):
    if not rows:return
    tmp=p.with_suffix('.new')
    with tmp.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    tmp.replace(p)
def label(c,i):return f'{c}-{i}'
def status(stage,**kw):
    x=dict(utc=now(),stage=stage,total=len(queue),done=len(list(out.glob('*/success.json'))),**kw)
    print(json.dumps(x),flush=True);dump(F/'progress.json',x)
def flush():
    if os.getenv('COLD_CACHE')!='1':return
    os.sync()
    Path('/proc/sys/vm/drop_caches').write_text('3\n')
def available():
    return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])/2**20
def clean():
    assert W.parent==F and W.name=='active' and not W.is_symlink() and shutil.rmtree.avoids_symlink_attacks
    if W.exists():
        assert (W/'.owner').read_text()=='final10'
        shutil.rmtree(W)
def checkhost():
    assert len(os.sched_getaffinity(0))==48
    for i in range(61):
        busy=[]
        for p in Path('/proc').glob('[0-9]*/statm'):
            try:
                if int(p.read_text().split()[1])*4096>250*1024**2:busy.append(p.parent.name)
            except (OSError,IndexError):pass
        if (not busy or os.getenv('ALLOW_BUSY')=='1') and available()>120:break
        if i==60:raise RuntimeError('resource conflict '+str(busy))
        time.sleep(10)
    if shutil.disk_usage(F).free<38*2**30:raise RuntimeError('space limit')
cg=Path('/sys/fs/cgroup')/Path('/proc/self/cgroup').read_text().split('::')[-1].strip().lstrip('/')
if not (cg/'cpu.stat').exists():cg=Path('/sys/fs/cgroup')
def cgvalues(f):
    return {k:int(v) for k,v in (s.split() for s in (cg/f).read_text().splitlines())}
def io():
    rows=(cg/'io.stat').read_text().splitlines()
    return {k:sum(int(t.split('=')[1]) for row in rows for t in row.split() if t.startswith(k+'=')) for k in ('rbytes','wbytes')}
def call(stage,env,d,log):
    status(stage,case=d.parent.name,attempt=d.name)
    args=[sys.executable,'-Bu',str(S/'collect5.py')] if stage=='collect' else ['bash',str(S/'task.sh'),stage]
    cpu=cgvalues('cpu.stat')['usage_usec'];before=io();mem=available();start=now();t=time.monotonic()
    p=subprocess.Popen(args,stdout=log,stderr=subprocess.STDOUT,env=env,cwd=F,start_new_session=True)
    high=resident=anon=0;timeout=False
    try:
        while p.poll() is None:
            m=cgvalues('memory.stat')
            high=max(high,int((cg/'memory.current').read_text()))
            anon=max(anon,m['anon']);resident=max(resident,m['anon']+m['file_mapped'])
            if time.monotonic()-t>int(os.environ['STAGE_TIMEOUT']):
                timeout=True;break
            time.sleep(.25)
    finally:
        if p.poll() is None:
            try:os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError:pass
        p.wait()
    elapsed=time.monotonic()-t;sec=(cgvalues('cpu.stat')['usage_usec']-cpu)*1e-6
    after=io()
    phases.append(dict(phase=stage,start=start,exit=p.returncode,elapsed_s=elapsed,cgroup_cpu_s=sec,vm_pct=100*sec/48/elapsed,available_before_gib=mem,peak_cgroup_with_cache_gib=high/2**30,peak_anon_gib=anon/2**30,peak_anon_mapped_gib=resident/2**30,read_bytes=after['rbytes']-before['rbytes'],write_bytes=after['wbytes']-before['wbytes']))
    dump(d/'processes.json',phases)
    if timeout or p.returncode:raise RuntimeError(stage+' failed: '+str(p.returncode)+(' timeout' if timeout else ''))
