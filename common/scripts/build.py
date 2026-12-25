"""Materialize the published kernels in a private, relocatable Linux workspace."""
from pathlib import Path
import json,os,sys,shutil,subprocess,concurrent.futures,ctypes
here=Path(__file__).resolve().parent
common=here.parent
artifact=common.parent
def source(i):return next(artifact.glob(f'E{i}-*/code'))
def copy(a,b):
    if a.is_dir():shutil.copytree(a,b,dirs_exist_ok=True)
    else:b.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(a,b)
def setup(root,n):
    f=root/'final10'
    copy(common/'core',root)
    copy(common/'dependencies/vendor',root/'vendor')
    copy(here/'vm-env.sh',root/'scripts/vm-env.sh')
    copy(source(1),f)
    copy(common/'parameters',f/'parameters')
    for name in ('64','74','j850-74'): copy(f/'parameters'/(name+'.json'),f/'src'/(name+'.json'))
    for name in ['bin','tools','final10/results','formal-20261223','m74-pilot/next/cache10/bin']:
        (root/name).mkdir(parents=True,exist_ok=True)
    for d in [root/'rs64-l1-repair/complete64',root/'dense-key-test/core27']:
        for name in ('bin','tools'):(d/name).symlink_to(root/name)
    for i,name in [(3,'ablation'),(4,'allocation')]:
        dest=f/name
        copy(f/'src',dest/'src')
        copy(source(i)/'overrides',dest/'src')
        copy(source(i)/'trial.py',dest/'trial.py')
        (dest/'results').mkdir()
        (dest/'gaussian').symlink_to(f/'gaussian')
    for d in [f,f/'allocation',f/'ablation']:
        q=(here/'queue_base.py').read_text().replace("=='final10'","==F.name")
        (d/'src/queue5.py').write_text(q+'\n'+(d/'trial.py').read_text())
    copy(source(2),f/'basic')
    for name in ('codec','crypt'):
        (f/'basic'/name).rename(f/name)
        (f/name/'data').mkdir()
    (f/'basic/results').mkdir()
    # Bind only scheduling variables. The 48-bit RNS width and primitive roots are mathematical parameters.
    changes={'GOMAXPROCS=48':'GOMAXPROCS='+str(n),'--threads 48':'--threads '+str(n),
      'OMP_NUM_THREADS=48':'OMP_NUM_THREADS='+str(n),'RS_TEAM=48':'RS_TEAM='+str(n),
      'threads=48':'threads='+str(n),'threads==48':'threads=='+str(n),'workers=48':'workers='+str(n),
      "['threads']==48":"['threads']=="+str(n),"['gomaxprocs']==48":"['gomaxprocs']=="+str(n),
      'sched_getaffinity(0))==48':'sched_getaffinity(0))=='+str(n),
      '/(48*w)':'/('+str(n)+'*w)','/(48*online)':'/('+str(n)+'*online)','sec/48/elapsed':'sec/'+str(n)+'/elapsed'}
    for d in [f,root/'m74-pilot']:
        for p in d.rglob('*'):
            if p.suffix not in ('.py','.sh') or not p.is_file():continue
            text=p.read_text()
            for k,v in changes.items():text=text.replace(k,v)
            if p.suffix=='.py':compile(text,str(p),'exec')
            p.write_text(text)
    for p in (f/'gaussian.go',f/'basic/noise.go'):
        import re
        p.write_text(re.sub(r'\b48\b',str(n),p.read_text()))
    for p in [root/'code',f/'go10',f/'go15',f/'go2']:
        (p/'vendor').symlink_to(root/'vendor')
def build(root,jobs):
    f=root/'final10'
    env=dict(os.environ,GOWORK='off',GOPROXY='off',GOTOOLCHAIN='local',CGO_ENABLED='1',GOMAXPROCS=str(jobs),OPENBLAS_NUM_THREADS='1')
    def run(d,*args):
        print('Building',d.name,args[-1],flush=True)
        subprocess.run(args,cwd=d,check=True,env=env)
    def go(d,out,src,shared=False):
        run(d,'go','build','-mod=vendor',*(['-trimpath','-buildmode=c-shared'] if shared else []),'-o',str(out),src)
    go(root/'code',root/'bin/librsarith.core20.so','./cmd/rsarith',True)
    for name,exe in [('go2','ck2'),('go15','ck15'),('go10','ck10')]:go(f/name,f/exe,'.')
    go(f/'go10',f/'gaussian',str(f/'gaussian.go'))
    for file in ('ck','noise'):
        copy(f/'basic'/(file+'.go'),f/'go10'/file/'main.go')
        go(f/'go10',f/'basic'/file,'./'+file)
    run(f/'codec','g++','-std=c++17','-O3','-fPIC','-shared','-o','recurrence.so','recurrence.cpp')
    m=root/'m74-pilot'
    go(root/'code',m/'next/cache10/bin/libpublic.so',str(m/'next/cache10/mask.go'),True)
    for ref in (root/'code/reference',root/'rs64-l1-repair/complete64/code/reference',root/'dense-key-test/core27/code/reference'):
        run(ref,sys.executable,'-B','-c','import runtime;runtime.build()')
    def native(item):
        out,src=item
        run(m,'g++','-std=c++17','-O3','-march=native','-fPIC','-shared','-mprefer-vector-width=512',
            '-fno-strict-aliasing','-fno-fast-math','-ffp-contract=off','-fopenmp','-fno-gnu-unique',
            '-I.','-Inext','-I../code/reference/backend/base/native','-o',out+'.so',src+'.cpp')
        ctypes.CDLL(str(m/(out+'.so')))
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(native,json.loads((here/'native.json').read_text()).items()))
    for sub in ('ablation','allocation',''):
        for p in (f/sub/'src').glob('*.sh'):run(f,'bash','-n',str(p))
    (root/'built').write_text('ok\n')
