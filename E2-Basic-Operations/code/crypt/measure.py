"""RS Group III Encrypt/Decrypt only. All inputs are reproducible public test fixtures."""
import hashlib,math,json,os,sys,subprocess,time
from pathlib import Path
import numpy as np
from check import MonomialRing,Even,sampler
from words import packed,unpacked
from codec import Codec
import fiveenv as f
if not __debug__: raise RuntimeError("checks required")
base=Path(__file__).resolve().parent
seed=int(os.environ['SEED'])
assert 1<=seed<=10 and len(os.sched_getaffinity(0))==48
N=64824
q=2**46+15
r=34359738421
Q=q*r**10
domain=f'five-v1/rs10/{seed}'
ref=json.loads((base/'expected.json').read_text())[str(seed)]
class Basis:
    """Signed integer six-term maps, with no fixed-width modular truncation."""
    def __init__(self,rows):
        self.idx=rows.tolist()
        assert len(self.idx)==N
    def to_schur(self,x):
        u=list(map(int,x));u.append(0)
        return np.asarray([u[i]+u[a]+u[b]-u[c]-u[d]-u[e] for i,(a,b,c,d,e) in enumerate(self.idx)],object)
    def to_monomial(self,x):
        u=[0]*(N+1)
        for i,(a,b,c,d,e) in enumerate(self.idx):
            u[i]=int(x[i])-u[a]-u[b]+u[c]+u[d]+u[e]
        return np.asarray(u[:-1],object)

# Same rejection sampler as m74-pilot/next/depth10/keymake.py.
def mask(seed,W,length=N):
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

def fixture():
    s=np.zeros(N,dtype=object)
    idx=sampler(domain,'secret').sample(range(N),128)
    s[idx[:64]]=1;s[idx[64:]]=-1
    raw=subprocess.check_output([str(base.parent/'gaussian'),domain+'/basic/keys',str(N),'5'])
    err=np.frombuffer(raw,np.int8).reshape(5,N)[4].astype(object)
    a=mask(hashlib.sha256((domain+'/basic/public').encode()).digest(),Q)
    # As in the public-key fixture, serialize residues as positive representatives.
    T=MonomialRing(Even(74));T.schur.workers=8
    try:
        b=T.normalize(err-T.multiply(s,a,Q),Q)
        return s,np.array([b%Q,a],dtype=object)
    finally:
        if T.schur._pool:T.schur._pool.shutdown()

def noise(tag):
    p=subprocess.run([str(base.parent/'basic/noise'),tag,str(N),'2'],capture_output=True,check=True)
    a=np.frombuffer(p.stdout,np.int8).reshape(2,N)
    assert 3.1<a.std()<3.3 and abs(a).max()<=19
    return a,json.loads(p.stderr)

def encrypt(msg,m,tag,err):
    rng=sampler(domain,tag)
    b,a=A.normalize(pk,m)
    u=np.array([rng.choice([-1,0,1]) for _ in range(N)],dtype=object)
    e0,e1=err.astype(object)
    c0=A.normalize(A.multiply(b,u,m)+msg+e0,m)
    c1=A.normalize(A.multiply(a,u,m)+e1,m)
    return packed([[c0,c1]],m)
def decrypt(ct,m):
    z=unpacked(ct)[0]
    x=z[-1]
    for term in z[-2::-1]:
        x=A.normalize(term+A.multiply(x,s,m),m)
    return x

data=f.vector()
assert f.digest(data)==ref['vector']
x=np.frombuffer(data,'<c16')
assert len(x)==32412
E=Codec()
mx=E.encode(x,np.longdouble(r))
assert f.digest(np.asarray(mx,'<i8').tobytes())==ref['coeff_hash']
s,pk=fixture()
A=MonomialRing(Even(74));A.schur.workers=48
original=A.basis
A.basis=Basis(E.rows)
rows=[]
for level in (10,5,1):
    m=q*r**level
    tag='basic/'+str(level)+'/x'
    err,nt=noise(domain+'/'+tag)
    t=f.stamp()
    ct=encrypt(mx,m,tag,err)
    enc=f.diff(t,f.stamp())
    t=f.stamp()
    out=decrypt(ct,m)
    dec=f.diff(t,f.stamp())
    # Untimed verification on every decrypted coefficient with the independent tensor conversion.
    sc=original.to_schur(out)
    assert np.array_equal(sc,A.to_schur(out)) and np.array_equal(A.from_schur(sc),out)
    decoded=(E.plan.apply(np.asarray(sc,dtype=float)/r,E.V)/E.delta)[E.heads]
    bits=-math.log2(float(np.max(abs(decoded-x))))
    assert abs(bits-ref['bits'][str(level)])<1e-9,(level,bits,ref['bits'][str(level)])
    total={k:v+nt[k] for k,v in enc.items()}
    rows.append(dict(level=level,logq=math.log2(m),times=dict(Encrypt=total,Decrypt=dec),
        sampling=nt,encrypt_core=enc,input_bits=bits,exact_conversion=True))
    print('seed',seed,'level',level,'checks OK',flush=True)
    del ct,out
# Check the full-width maps after timing on ciphertext-sized data.
probe=A.normalize(pk[1],Q)
assert np.array_equal(A.to_schur(probe),original.to_schur(probe))
assert np.array_equal(A.from_schur(probe),original.to_monomial(probe))
p=base/'data'/f'rs10-{seed}.json'
assert not p.exists()
f.write(p,dict(series='crypt',profile='rs10',seed=seed,vector=ref['vector'],coeff_hash=ref['coeff_hash'],
    N=N,slots=len(x),scale=r,cores=len(os.sched_getaffinity(0)),full_width_checked=True,rows=rows,
    utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())))
