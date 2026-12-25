"""Rebuild per-experiment CSVs in isolation. Reference mode compares every cell."""
import csv,json,math,os,re,sys,tempfile,shutil,subprocess
from pathlib import Path
from collections import defaultdict
here=Path(__file__).resolve().parent
A=here.parents[1]
dirs={i:next(A.glob(i+'-*')) for i in ('E1','E2','E3','E4')}
groups=dict(main='E1',basic='E2',ablation='E3',allocation='E4')
def read(p):return json.loads(p.read_text())
def check(x,y):
    if x==y:return True
    try:return math.isclose(float(x),float(y),rel_tol=1e-11,abs_tol=1e-12)
    except ValueError:return False
def compare(new,old):
    with new.open(newline='') as a,old.open(newline='') as b:
        for i,(x,y) in enumerate(zip(csv.reader(a),csv.reader(b),strict=True)):
            if len(x)!=len(y) or not all(check(k,v) for k,v in zip(x,y)):raise ValueError(f'{old} row {i+1} differs')
def export(csvroot,dest,reference):
    saved=set()
    for path in sorted(csvroot.glob('*.csv')):
        k=path.stem
        buckets=defaultdict(list)
        with path.open(newline='') as f:
            for row in csv.DictReader(f):
                if k in {'coverage','rounds','intervals','processes','pairing','counter_flags'}:i=groups[row['batch']]
                elif k.startswith('basic'):i='E2'
                elif k.startswith('ablation'):i='E3'
                elif k.startswith('allocation'):i='E4'
                else:i='E1'
                if k=='coverage' and not int(row['committed']):continue
                buckets[i].append(row)
        for i,rows in buckets.items():
            category='summary' if k.endswith(('means','sensitivity','dispersion','outcomes','coverage')) or k.startswith('table') else 'detail'
            name=re.sub(r'^table\d+_','',path.name)
            p=dest/i/category/name
            p.parent.mkdir(parents=True,exist_ok=True)
            with p.open('w',newline='') as f:
                w=csv.DictWriter(f,fieldnames=list(rows[0]))
                w.writeheader();w.writerows(rows)
            if reference:
                ref=dirs[i]/'result'/category/name
                compare(p,ref);saved.add(ref)
    if reference:
        expected={p for d in dirs.values() for p in (d/'result').glob('*/*.csv')}
        assert saved==expected,(expected-saved,saved-expected)
        print('Checked every cell in',len(saved),'CSV files.')
def report(live=None,output=None):
    if not __debug__:raise RuntimeError('Use Python without -O')
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp);s=d/'scripts';s.mkdir()
        for p in [here/'audit.py',*A.glob('E*/code/analysis/*.py')]:shutil.copyfile(p,s/p.name)
        b=d/'results';r=b/'raw';r.mkdir(parents=True)
        workers=48
        if live:
            live=Path(live).resolve()
            workers=read(live/'settings.json')['machine']['workers']
            f=live/'final10'
            for name in groups:
                folder=f if name=='main' else f/name
                for p in (folder/'results').glob('*/success.json'):
                    src=p.parent/read(p)['attempt'];dst=r/name/p.parent.name
                    dst.mkdir(parents=True);shutil.copyfile(p,dst/p.name)
                    for obj in src.glob('*.json'):
                        if obj.is_file() and not obj.is_symlink():shutil.copyfile(obj,dst/obj.name)
            for name in ('codec','crypt'):
                if (f/name/'data').is_dir():shutil.copytree(f/name/'data',b/name)
        else:
            for name,i in {**groups,'codec':'E2','crypt':'E2'}.items():
                shutil.copytree(dirs[i]/'result/raw'/name,(r if name in groups else b)/name)
        def run(program):
            subprocess.run([sys.executable,'-B',str(s/(program+'.py'))]+([] if live else ['--complete']),
               check=True,env=dict(os.environ,WORKERS=str(workers)),cwd=d)
        run('audit')
        if (r/'main').exists():
            run('main_results');run('dispersion')
            if list((r/'main').glob('rs74-*')):
                run('paired_rs74');run('rs74_sensitivity')
            run('table_inputs')
        if (r/'basic').exists():run('basic_results')
        if (r/'ablation').exists():run('ablation_results')
        if (r/'allocation').exists():run('coverage_rs64')
        out=d/'export'
        export(b,out,not live)
        if output:
            path=Path(output)
            if path.exists():raise FileExistsError(path)
            shutil.copytree(out,path)
            print('Results:',path)
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    parser.add_argument('--live',type=Path)
    a=parser.parse_args()
    report(a.live,a.output)
