"""Public benchmark seeds only. Never use outputs for private data."""
from fiveenv import *
import multiprocessing as mp,traceback
import runtime
runtime.build()
import prepare as p
import numpy as np
if not small:from check import Even
cfg=read(S/('64.json' if small else '74.json'))
if os.environ['SERIES']=='j850':cfg=read(S/'j850-74.json')
cfg['seed']=i
d.mkdir(parents=True);keydir=d/'keys';keydir.mkdir();(d/'private').mkdir()
write(d/'manifest.json',cfg)
with watch('parameter_init'):
    A=p.MonomialRing(p.CRTNTTRing(64,1) if small else Even(74))
    A.schur.workers=1
    n=A.n;count=cfg['d']
    assert cfg['h']==128 and n==cfg['N']
    q,Q,P,G=[int(cfg[k]) for k in ('q','Q','special','base')]
    D=cfg['gadget_rows'];original=Q
    if deep:
        import keymake as km
        Q,P,G,D=km.Q,km.P,km.G,km.rows
        keydir=km.storage;keydir.mkdir(mode=0o700)
    M=P*Q;width=(M.bit_length()+7)//8
    assert G**(D-1)<Q<G**D and (not deep or width==216)
def rng(domain):return p.sampler(seed,domain)
noise=errors('key_errors',n,1+(count+1)*D,'key_noise')
def pair(target,mod,domain,index=0):
    a=rng(domain+'/mask');e=rng(domain+'/error')
    u=np.array([a.randrange(mod) for _ in range(n)],dtype=object)
    err=noise[index].astype(object)
    return A.normalize(target+err-A.multiply(s,u,mod),mod),u
def pack(row,mod):
    w=(mod.bit_length()+7)//8
    return b''.join((int(v)%mod).to_bytes(w,'little') for component in row for v in component)
def meta(mod,rows):
    return json.dumps(dict(format='public-fixed-width-v1',n=n,rows=rows,width=(mod.bit_length()+7)//8,modulus=str(mod),byteorder='little')).encode()
def record(path,b):
    with path.open('xb') as f:f.write(b)
with watch('secret'):
    s=np.zeros(n,dtype=object);idx=rng('secret').sample(range(n),128)
    s[idx[:64]]=1;s[idx[64:]]=-1
with watch('public'):pub=pair(0,original,'public')
with watch('serialize_sk_pk'):
    sk=json.dumps(list(map(int,s))).encode();pk=pack(pub,original);pm=meta(original,1)
with watch('write_sk_pk'):
    record(d/'private/secret.json',sk);record(d/'keys/public.bin',pk);record(d/'keys/public.json',pm)
with watch('targets'):
    if small:
        B=p.StructuredTraceAlgebra(A);B.multiplication_method='toom'
        targets=B.phi(s);assert B.d==count
    else:targets=A.root_swap(s)
    square=A.multiply(s,s,Q)
    assert len(targets)==count
print('targets ready',count,D,costs,flush=True)
# Workers keep their own rows through all three barriers. Only phase durations
# and counts travel over pipes. Parent wall time includes load imbalance once.
ctx=mp.get_context('fork');workers=48
ticket=ctx.Value('i',0)
def worker(conn):
    try:
        raw=[];packets=[]
        conn.send('ready')
        assert conn.recv()=='compute'
        t=stamp()
        while True:
            with ticket.get_lock():
                j=ticket.value;ticket.value+=1
            if j>count:break
            target=targets[j] if j<count else square
            for k in range(D):
                dom=f'evk/{j}/{k}'
                if deep:
                    a=hashlib.sha256((seed+'/'+dom+'/mask').encode()).digest()
                    mask=km.mask(a,M);e=rng(dom+'/error')
                    err=noise[1+j*D+k].astype(object)
                    b=A.normalize((P*G**k)*target+err-A.multiply(s,mask,M),M)
                    row=(a,b)
                else:row=pair((P*G**k)*target,M,dom,1+j*D+k)
                raw.append((j,k,row))
        conn.send((diff(t,stamp()),len(raw)))
        assert conn.recv()=='pack'
        t=stamp()
        for j,k,row in raw:
            if deep:
                packet=row[0]+km.encode(row[1],M)
                packet+=hashlib.sha256(packet).digest()
            else:packet=pack(row,M)
            packets.append((j,k,packet))
        header=meta(M,D)
        conn.send((diff(t,stamp()),len(packets)))
        assert conn.recv()=='write'
        t=stamp()
        for j,k,b in packets:
            if deep:record(km.filename(j,k),b)
            else:
                name='relin' if j==count else f'trace-{j:03d}'
                with (keydir/(name+'.bin')).open('xb' if k==0 else 'ab') as f:f.write(b)
                if k==D-1:record(keydir/(name+'.json'),header)
        conn.send((diff(t,stamp()),len(packets)))
        conn.recv()
    except BaseException:
        traceback.print_exc();os._exit(2)
def receive(c):
    if not c.poll(2400):raise TimeoutError('worker timeout')
    return c.recv()
procs=[];channels=[];details={}
try:
    for _ in range(workers):
        a,b=ctx.Pipe()
        proc=ctx.Process(target=worker,args=(b,));proc.start();b.close()
        procs.append(proc);channels.append(a)
    assert all(receive(c)=='ready' for c in channels)
    for stage,op in [('evaluation','compute'),('serialize_evaluation','pack'),('write_evaluation','write')]:
        t=stamp()
        for c in channels:c.send(op)
        replies=[receive(c) for c in channels]
        duration=diff(t,stamp())
        assert sum(size for _,size in replies)==(count+1)*D
        for k in fields[1:]:duration[k]+=sum(x[k] for x,_ in replies)
        costs[stage]=duration;details[stage]=replies
        print(stage,duration,flush=True)
    for c in channels:c.send('exit')
    for proc in procs:proc.join();assert proc.exitcode==0
finally:
    for proc in procs:
        if proc.is_alive():proc.kill()
if deep:
    assert all(km.valid(j,k) for j in range(count+1) for k in range(D))
    write(km.p/'results/keygen.json',dict(tag=km.tag))
else:
    for j in range(count+1):
        name='relin' if j==count else f'trace-{j:03d}'
        assert (keydir/(name+'.bin')).stat().st_size==n*2*D*width
    write(d/'evk.json',dict(rows=D,keys=count+1))
write(R/'keys.json',dict(costs=costs,count=count+1,rows=D,public_hash=digest(pk),workers=details,logQ=math.log2(Q),logP=math.log2(P)))
