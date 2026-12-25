"""Serial Linux runner. Analysis is also available without Linux via report.py."""
import argparse,fcntl,json,os,platform,resource,shutil,subprocess,sys,time,traceback
from pathlib import Path
import build,report
from report import read
from importlib.util import spec_from_file_location,module_from_spec
here=Path(__file__).resolve().parent
cfg=read(Path(os.environ.get('ART_CONFIG',here.parent/'config.json')))
p=cfg['protocol'];m=cfg['machine'];n=m['workers']
os.umask(0o077)
def save(path,obj):
    t=path.with_suffix('.pending');t.write_text(json.dumps(obj,indent=2)+'\n');t.replace(path)
def host(run):
    if not __debug__:raise SystemExit('Keep assertions enabled')
    if sys.platform!='linux' or platform.machine()!='x86_64':raise SystemExit('Measurements require Linux x86-64. Use verify_all.sh for offline checks.')
    assert p==read(here.parent/'config.json')['protocol']
    assert p['quick']==[1] and p['full']==list(range(1,11))
    assert 1<=n<=48 and 1<=m['build_jobs']<=48 and m['stage_timeout_seconds']>0
    avail=sorted(os.sched_getaffinity(0))
    if len(avail)<n:raise SystemExit('Lower machine.workers for the permitted CPU set')
    os.sched_setaffinity(0,avail[:n])
    for cmd in ('go','gcc','g++','c++','bash'):
        if not shutil.which(cmd):raise SystemExit('Missing '+cmd)
    os.environ.pop('PYTHONPATH',None)
    os.environ.pop('GOFLAGS',None)
    os.environ.update(GOTOOLCHAIN='local',GOWORK='off',GOPROXY='off',OPENBLAS_NUM_THREADS='1',
                      OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',NUMEXPR_NUM_THREADS='1',GOMAXPROCS=str(n))
    go=subprocess.check_output(['go','version'],text=True).strip()
    if 'go1.25.5 ' not in go:raise SystemExit('Use Go 1.25.5 on PATH')
    flags=set(Path('/proc/cpuinfo').read_text().split('flags',1)[1].splitlines()[0].split())
    missing={'avx512f','avx512dq','avx512bw','avx512vl','fma','avx2'}-flags
    if missing:raise SystemExit('Missing CPU instructions '+str(missing))
    from importlib.metadata import version
    packages={}
    for spec in (here.parent/'dependencies/requirements.txt').read_text().splitlines():
        name,v=spec.split('==');packages[name]=version(name)
        if packages[name]!=v:raise SystemExit(f'Expected {spec}, found {packages[name]}')
    if sys.version_info[:2]!=(3,12):raise SystemExit('Use CPython 3.12 for measurements')
    subprocess.run(['g++','-x','c++','-E','-'],input=b'#include <gmp.h>\n',stdout=subprocess.DEVNULL,check=True)
    info=dict(system=platform.platform(),python=sys.version,go=go,packages=packages,
              cpu=sorted(os.sched_getaffinity(0)),compiler=subprocess.check_output(['g++','--version'],text=True).splitlines()[0])
    print(json.dumps(info),flush=True)
    if run:
        work=Path(os.getenv('ART_WORK',build.artifact.parent/'artifact-runs')).expanduser().resolve()
        while not work.exists():work=work.parent
        disk=shutil.disk_usage(work).free/2**30
        mem=int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])/2**20
        print(f'Available RAM {mem:.1f} GiB, free space {disk:.1f} GiB at {work}',flush=True)
        if disk<38:raise SystemExit('Need at least 38 GiB of free workspace')
        if mem<=120:print('Warning: initial trial will wait for more than 120 GiB available',flush=True)
        soft,hard=resource.getrlimit(resource.RLIMIT_MEMLOCK)
        if 0<=soft<512*2**20:
            if hard<0 or hard>=512*2**20:resource.setrlimit(resource.RLIMIT_MEMLOCK,(512*2**20,hard))
            else:raise SystemExit('Need a locked-memory allowance of at least 512 MiB')
        cg=Path('/sys/fs/cgroup')/Path('/proc/self/cgroup').read_text().split('::')[-1].strip().lstrip('/')
        if not (cg/'cpu.stat').exists():cg=Path('/sys/fs/cgroup')
        for name in ['memory.current','memory.stat','cpu.stat','io.stat','memory.events']:
            if not (cg/name).is_file():raise SystemExit('Missing cgroup v2 counter '+name)
        for d in (cg,*cg.parents):
            if d==Path('/sys/fs'):break
            for file in ('cpu.max','memory.max'):
                if not (d/file).exists():continue
                fields=(d/file).read_text().split()
                if fields[0]=='max':continue
                if file=='cpu.max' and int(fields[0])<int(fields[1])*n:raise SystemExit('CPU quota below workers')
                if file=='memory.max' and int(fields[0])<120*2**30:raise SystemExit('Memory limit below 120 GiB')
        if m['drop_host_caches'] and not os.access('/proc/sys/vm/drop_caches',os.W_OK):raise SystemExit('Host cache reset unavailable')
    return info
def loadqueue(path):
    spec=spec_from_file_location('queue5',path/'src/queue5.py')
    module=module_from_spec(spec);spec.loader.exec_module(module)
    return module
def trials(group,cases):
    q=loadqueue(group)
    q.queue=[(c,i) for c in cases for i in seeds]
    q.clean()
    for c,i in q.queue:
        folder=group/'results'/f'{c}-{i}'
        if (folder/'success.json').exists():continue
        folder.mkdir(exist_ok=True)
        d=folder/str(max([int(x.name) for x in folder.iterdir() if x.name.isdigit()]+[0])+1)
        d.mkdir()
        try:q.run(c,i,d)
        except BaseException:
            q.dump(d/'failure.json',dict(reason=traceback.format_exc(),utc=q.now()))
            raise
        finally:q.clean()
    q.status('finished')
def basic(f):
    env=dict(os.environ,SEEDS=str(len(seeds)))
    subprocess.run([sys.executable,'-Bu','basic_driver.py'],cwd=f/'basic',env=env,check=True)
    q=loadqueue(f)
    for mode in ['codec','crypt']:
        folder=f/mode;refs={}
        for i in seeds:
            label=f'rs10-{i}'
            d=f/'basic/results'/label
            v=read(d/read(d/'success.json')['attempt']/'measurement.json')
            refs[str(i)]=dict(vector=v['vector'],bits={str(x['level']):x['bits']['input'] for x in v['rows']})
            if mode=='crypt':
                refs[str(i)]['coeff_hash']=read(f/'codec/data'/(label+'.json'))['rows'][0]['coeff_hash']
        save(folder/'expected.json',refs)
        mp=f.parent/'m74-pilot'
        paths=[mp/'next'/x for x in ('fast10','depth10','dc24','wide')]+[mp/'next',mp,f.parent/'dense-key-test/core27/scripts',f.parent/'formal-20261223',f/'src',f.parent/'code/reference',f/'codec']
        for i in seeds:
            if (folder/'data'/f'rs10-{i}.json').exists():continue
            print(mode,i,flush=True)
            q.flush()
            env.update(SEED=str(i),CASE='rs10',JOB=str(folder),RECORD=str(folder),OMP_NUM_THREADS=str(n),
                       OMP_WAIT_POLICY='PASSIVE',GOMP_SPINCOUNT='0',RS_ARITH_LIBRARY='librsarith.core20.so',
                       GOMEMLIMIT='32GiB',PYTHONPATH=str(folder) if mode=='codec' else os.pathsep.join(map(str,paths)))
            subprocess.run([sys.executable,'-Bu',str(folder/'measure.py')],cwd=folder if mode=='codec' else mp,
                           env=env,timeout=m['stage_timeout_seconds'],check=True)
def main():
    global seeds
    parser=argparse.ArgumentParser()
    parser.add_argument('action',choices=['check','build','plan','all','E1','E2','E3','E4'])
    parser.add_argument('mode',nargs='?',choices=['quick','full'],default='quick')
    args=parser.parse_args();seeds=p[args.mode]
    ids=['E1','E2','E4','E3'] if args.action in ('plan','all') else [args.action]
    if args.action=='plan':
        for k in ids:print(k,len(seeds)*len(p[k]),*p[k])
        print('seeds',seeds,'workers',n)
        return
    run=args.action not in ('check','build')
    info=host(run or args.action=='check')
    if args.action=='check':return
    base=Path(os.getenv('ART_WORK',build.artifact.parent/'artifact-runs')).expanduser().resolve()
    if base==build.artifact or build.artifact in base.parents:raise SystemExit('Choose a work path outside the artifact')
    base.mkdir(parents=True,exist_ok=True)
    lock=(base/'.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    root=base/args.mode
    if not root.exists():
        root.mkdir();save(root/'settings.json',cfg);save(root/'host.json',info)
        build.setup(root,n)
        (root/'ready').touch()
    if not (root/'ready').exists() or read(root/'settings.json')!=cfg or read(root/'host.json')!=info:
        raise SystemExit('Workspace incomplete or settings changed. Use a new ART_WORK.')
    if not (root/'built').exists():build.build(root,m['build_jobs'])
    if not run:return
    os.environ.update(ART_ROOT=str(root),ROOT=str(root),WORKERS=str(n),PY=sys.executable,RS_TEAM=str(n),
        COLD_CACHE=str(int(m['drop_host_caches'])),ALLOW_BUSY=str(int(m['allow_busy_host'])),
        STAGE_TIMEOUT=str(m['stage_timeout_seconds']),PYTHONDONTWRITEBYTECODE='1')
    f=root/'final10'
    for k in ids:
        print('Starting',k,args.mode,flush=True)
        if k=='E2':basic(f)
        else:
            if k in ('E3','E4'):trials(f,['rs10' if k=='E3' else 'rs64'])
            trials({'E1':f,'E3':f/'ablation','E4':f/'allocation'}[k],p[k])
    # A summary is final only when each requested profile and client pass was committed.
    required=[]
    for k in ids:
        group={'E1':f,'E2':f/'basic','E3':f/'ablation','E4':f/'allocation'}[k]
        for c in p[k]:
            for i in seeds:
                if c in ('codec','crypt'):
                    required.append(f/c/'data'/f'rs10-{i}.json')
                else:
                    required.append(group/'results'/f'{c}-{i}'/'success.json')
    missing=[str(z) for z in required if not z.is_file()]
    if missing:raise RuntimeError('Missing trial records: '+', '.join(missing))
    print('Requested records present:',len(required),flush=True)
    report.report(root,base/(args.mode+'-report-'+str(time.time_ns())))
if __name__=='__main__':main()
