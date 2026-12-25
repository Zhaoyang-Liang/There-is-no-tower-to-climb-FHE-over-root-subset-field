"""A single, reusable set of experimental public rows. One component uses a public seed.
The noise source and domain are separate from all public seeds. Never export secrets.
"""
from check import *
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from time import perf_counter as T,process_time as CPU
from sympy import nextprime
import secrets,hashlib,shutil,resource
os.umask(0o077)
p=Path('next/depth10')
base=Path('next/evenfull/input')
cfg=json.loads((base/'manifest.json').read_text())
q=int(cfg['q']);prior=int(cfg['Q'])
r=int(nextprime(1<<35))
H=r**9
Q=prior*H
P=int(nextprime(1<<385));G=3**211
W=P*Q
rows=4;count=213;n=64824
assert math.gcd(W,G)==1 and math.gcd(P,Q)==1 and G**3<Q<G**rows and math.log2(W)<1722.09
assert cfg['d']==count and cfg['N']==n and cfg['m']==74 and cfg['h']==128
assert q==2**46+15
width=(W.bit_length()+7)//8
tag=hashlib.sha256(f'depth10.r1.{Q}.{P}.{G}.{n}.'.encode()+(base/'input.pkl').read_bytes()).hexdigest()[:18]
storage=Path('/dev/shm/rsbs-20261222')/('depth10-'+tag)
def mask(seed,W,length=n):
    # Independent uniform coefficients by rejection sampling. Re-expand from the public seed only.
    k=(W.bit_length()+7)//8
    mask_top=(1<<W.bit_length())-1
    buf=[];ctr=0
    while len(buf)<length:
        block=hashlib.shake_256(b'RS74-public-a-v1'+seed+ctr.to_bytes(4,'little')).digest(k*8192)
        for j in range(0,len(block),k):
            v=int.from_bytes(block[j:j+k],'little')&mask_top
            if v<W:
                buf.append(v)
                if len(buf)==length:break
        ctr+=1
    return np.array(buf,dtype=object)
def encode(x,m):
    w=(m.bit_length()+7)//8
    return b''.join((int(v)%m).to_bytes(w,'little') for v in x)
def filename(index,k):return storage/f'row-{index:03d}-{k}.dat'
def valid(index,k):
    f=filename(index,k)
    if not f.exists():return False
    assert f.stat().st_size==n*width+64
    return True
def read(index,k):
    data=filename(index,k).read_bytes()
    seed=data[:32];b=data[32:-32]
    assert hashlib.sha256(data[:-32]).digest()==data[-32:]
    return b+encode(mask(seed,W),W)
def worker(index):
    target=targets[index] if index<count else square
    t=T();compute=cpu=save=pack=0.
    for k in range(rows):
        if valid(index,k):continue
        ta=T();ca=CPU()
        seed=secrets.token_bytes(32)
        a=mask(seed,W)
        rng=sampler(private,'rs74-d10-err-'+tag+f'-{index}-{k}-'+seed.hex())
        e=np.array([math.floor(rng.gauss(0,1)+.5) for _ in range(n)],object)
        b=A.normalize((P*G**k)*target+e-A.multiply(s,a,W),W)
        compute+=T()-ta;cpu+=CPU()-ca
        ta=T()
        packet=seed+encode(b,W)
        packet+=hashlib.sha256(packet).digest()
        pack+=T()-ta
        ta=T()
        path=filename(index,k)
        tmp=path.with_suffix('.building')
        tmp.write_bytes(packet)
        tmp.replace(path);assert valid(index,k)
        save+=T()-ta
    return dict(index=index,wall_s=T()-t,compute_s=compute,worker_cpu_s=cpu,save_s=save,packing_s=pack)
def verify(index,k):
    data=read(index,k)
    def unpack(z):
        return np.array([int.from_bytes(z[j:j+width],'little') for j in range(0,len(z),width)],object)
    b,a=unpack(data[:n*width]),unpack(data[n*width:])
    target=targets[index] if index<count else square
    z=A.normalize(b+A.multiply(s,a,W)-P*G**k*target,W)
    assert max(abs(z))<15
    return {'index':index,'k':k,'max_abs':int(max(abs(z))),'rms':float(np.sqrt(float(np.mean(z*z))))}
if __name__=='__main__':
    storage.mkdir(parents=True,exist_ok=True,mode=0o700)
    assert not storage.stat().st_mode&0o077
    todo=[i for i in range(count+1) if not all(valid(i,k) for k in range(rows))]
    required=sum(not valid(i,k) for i in todo for k in range(rows))*(64+n*width)
    print('needed and free',required,shutil.disk_usage(storage).free,flush=True)
    assert required+500_000_000<shutil.disk_usage(storage).free
    if not todo and (p/'results/keygen.json').exists():print('already ready');sys.exit()
    A=MonomialRing(Even(74));A.schur.workers=1
    s=np.array(json.load(open(base/'private/secret.json')),object);private=(base/'private/trial').read_text().strip()
    assert len(s)==n and np.count_nonzero(s)==128
    t=T();c=CPU();targets=A.root_swap(s);square=A.multiply(s,s,Q)
    assert targets.shape==(count,n)
    target_time=T()-t;target_cpu=CPU()-c; print('targets ready',target_time,flush=True)
    t=T();measure=[]
    with ProcessPoolExecutor(max_workers=48,mp_context=get_context('fork')) as pool:
        for rec in pool.map(worker,todo):
            measure.append(rec)
            if len(measure)%12==0:print('completed',len(measure),T()-t,flush=True)
    total=T()-t
    assert all(valid(i,k) for i in range(count+1) for k in range(rows))
    checks=[verify(i,k) for i,k in [(0,0),(212,3),(213,1)]]
    stats=dict(Q=math.log2(Q),P=math.log2(P),QP=math.log2(W),digit=math.log2(G),rows=rows,tag=tag,
               storage_bytes=(count+1)*rows*(n*width+64),workers=48,new_count=len(todo),target_s=target_time,
               target_cpu_s=target_cpu,generation_including_pack_and_io_s=total,checks=checks,
               sums={k:sum(v[k] for v in measure) for k in ['compute_s','worker_cpu_s','save_s','packing_s']})
    print(stats,flush=True)
    (p/'results/keygen.json').write_text(json.dumps(stats,indent=2))
    (p/'logs/keytimes.json').write_text(json.dumps(measure))
