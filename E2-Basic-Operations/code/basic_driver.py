"""B1/B2. Serialized by the same VM lock as A. No persistence of key files."""
from pathlib import Path
import sys,os,subprocess,time,shutil,json,traceback,math,hashlib
F=Path.cwd()
sys.path.insert(0,str(F.parent/'src'))
import queue5 as q

w=F/'work'
def clean():
    if w.exists():
        assert not w.is_symlink() and (w/'.owner').read_text()=='final10-basic'
        shutil.rmtree(w)
def check(c,i,d):
    r=q.read(w/('ck.json' if c=='ck10' else 'rs.json'))
    v=q.read(w/'setup/vector.json')
    assert r['slots']==32412 and r['vector']==v['hash']
    ref=F.parent/'results'/f'{c}-{i}'
    if (ref/'success.json').exists():
        assert q.read(ref/q.read(ref/'success.json')['attempt']/'vector.json')['hash']==r['vector']
    k=r['config']
    assert abs(k['LogQP']-(1705 if c=='ck10' else 1722))<.01 and k['MainWeight']==128 and k['EphemeralWeight']==0
    assert [a['level'] for a in r['rows']]==[10,5,1]
    for a in r['rows']:
        t=a['times']
        assert a['out_level']==a['level']-1 and abs(a['out_logscale']-35)<.01
        assert abs(a['logq']-46-35*a['level'])<.01
        assert all(math.isfinite(x) for x in a['bits'].values())
        assert set(t)==set('Encode Decode Encrypt Decrypt Add MulPlain Mul Relin Rescale Total'.split())
        for k in t['Total']:assert abs(t['Total'][k]-sum(t[j][k] for j in ['Mul','Relin','Rescale']))<1e-7
        assert all(x['wall_s']>0 for x in t.values())
    q.dump(d/'measurement.json',r)
def run(c,i,d):
    clean();q.checkhost()
    w.mkdir();(w/'.owner').write_text('final10-basic')
    e=dict(os.environ,SEED=str(i),CASE=c)
    phases=[]
    with (d/'run.log').open('ab',buffering=0) as log:
        for step in ('stage','keys','run'):
            q.dump(F/'progress.json',dict(case=c,seed=i,phase=step,utc=q.now()))
            q.flush()
            t=time.monotonic()
            cpu=q.cgvalues('cpu.stat')['usage_usec']
            p=subprocess.Popen(['bash','step.sh',step],env=e,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
            peak=0
            while p.poll() is None:
                peak=max(peak,q.cgvalues('memory.stat')['anon'])
                if time.monotonic()-t>int(os.environ['STAGE_TIMEOUT']):os.killpg(p.pid,9);p.wait();break
                time.sleep(.2)
            secs=time.monotonic()-t
            phases.append(dict(phase=step,peak_anon_bytes=peak,wall_s=secs,cpu_s=(q.cgvalues('cpu.stat')['usage_usec']-cpu)*1e-6,exit=p.returncode))
            q.dump(d/'processes.json',phases)
            if p.returncode:raise RuntimeError((c,i,step,p.returncode))
    check(c,i,d)
for c in ('ck10','rs10'):
    for i in range(1,int(os.environ['SEEDS'])+1):
        folder=F/'results'/f'{c}-{i}'
        if (folder/'success.json').exists():continue
        first=1+max([int(x.name) for x in folder.glob('*') if x.name.isdigit()]+[0])
        for j in range(first,first+2):
            d=folder/str(j)
            if d.exists():continue
            d.mkdir(parents=True)
            try:
                run(c,i,d)
                q.dump(folder/'success.json',dict(case=c,seed=i,attempt=str(j),utc=q.now()))
                break
            except Exception:
                q.dump(d/'failure.json',dict(reason=traceback.format_exc(),utc=q.now()))
                if j==first+1:raise
            finally:clean()
clean();q.flush()
assert len(list((F/'results').glob('*/success.json')))==2*int(os.environ['SEEDS'])
q.dump(F/'progress.json',dict(phase='finished',done=2*int(os.environ['SEEDS']),utc=q.now()))
