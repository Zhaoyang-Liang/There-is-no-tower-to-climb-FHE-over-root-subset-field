"""Single public-seed Group III trial. Never export keys or ciphertexts."""
import subprocess,resource,hashlib
import after as f, keymake as km, rskeys as fixture
from check import CapacityEmbedding,ExtendedCapacityEmbedding,sampler
from words import Pair,packed,unpacked
from pathlib import Path
import os,math,json,numpy as np
base=Path(os.environ['JOB']).parent
q,r,N,op=f.q,f.r,f.N,f.op
S=32412
assert N==S*2 and q==2**46+15 and r==34359738421 and len(os.sched_getaffinity(0))==48
levels=(10,5,1)
# Same material and canonical word representation as the depth-10 product kernel.
f.generic=f.b.lib
f.b.lib=f.c.CDLL(os.environ['RS_FLOW_LIB'])
f.b.lib.raw74.argtypes=[f.word,f.word,f.arr,f.arr,f.integer,f.integer,f.arr]
f.relin()
bank={l:f.Between(l) for l in levels}
print('projected',[(l,bank[l].d) for l in levels],flush=True)
A=fixture.ring();E=CapacityEmbedding(A);Ed=ExtendedCapacityEmbedding(A)
h=E.heads;assert len(h)==S
def expand(z):
    a=np.empty(N,complex);a[h]=z;a[E.conjugate[h]]=z.conj()
    return a
data=(base/'active/input.c128').read_bytes()
x=np.frombuffer(data,'<c16')
y=np.roll(x,-1)
assert len(x)==S and len(set(x))==S
s=np.load(km.storage/'basic-sk.npy',allow_pickle=False).astype(object)
assert np.array_equal(s,fixture.secret())
pkdata=(km.storage/'basic-pk').read_bytes()
size=((q*r**10).bit_length()+7)//8
pk=np.array([int.from_bytes(pkdata[i:i+size],'little') for i in range(0,len(pkdata),size)],object).reshape(2,N)
def noise(tag):
    p=subprocess.run([str(base.parent/'noise'),tag,str(N),'2'],capture_output=True,check=True)
    a=np.frombuffer(p.stdout,np.int8).reshape(2,N)
    assert 3.1<a.std()<3.3 and abs(a).max()<=19
    return a,json.loads(p.stderr)
def encrypt(msg,m,tag,err):
    rng=sampler(fixture.seed,tag)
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
def precision(v,z):
    err=float(np.max(np.abs(v-z)))
    assert math.isfinite(err) and err>0
    return -math.log2(err)
def diag(ct,m,scale,z):
    return precision(Ed.decode(decrypt(ct,m),np.longdouble(scale))[h],z)
def trial(l):
    m=q*r**l;n=m//r
    times={}
    tag='basic/'+str(l)
    err,nt=noise(fixture.seed+'/'+tag+'/x')
    err_y,_=noise(fixture.seed+'/'+tag+'/y')
    t=f.stamp()
    mx=E.encode(expand(x),np.longdouble(r))
    times['Encode']=f.diff(t,f.stamp())
    t=f.stamp();cx=encrypt(mx,m,tag+'/x',err);mult=f.diff(t,f.stamp())
    times['Encrypt']={k:v+nt[k] for k,v in mult.items()}
    t=f.stamp();out=decrypt(cx,m);times['Decrypt']=f.diff(t,f.stamp())
    t=f.stamp();decoded=E.decode(out,r)[h];times['Decode']=f.diff(t,f.stamp())
    my=E.encode(expand(y),np.longdouble(r))
    cy=encrypt(my,m,tag+'/y',err_y)
    assert (cx[:,1]!=cy[:,1]).any()
    plain=Pair(packed([[my,np.zeros_like(my)]],m),0)
    peak=int(max(abs(my)))
    t=f.stamp();add=op.linear([(1,cx),(1,cy)],m);times['Add']=f.diff(t,f.stamp())
    t=f.stamp();mp=op.raw([(Pair(cx,0),plain)],m,False,peak)[:,:2];times['MulPlain']=f.diff(t,f.stamp())
    prod,cost=bank[l].operate(cx,cy)
    for a,b in [('multiply','Mul'),('relinearize','Relin'),('rescale','Rescale'),('total','Total')]:times[b]=cost[a]
    assert cost['level']==l and bank[l].n==n and prod.shape==(1,2,N,f.extent(n))
    assert np.all(mp[:,0]!=0) or np.any(mp[:,1])
    print('computations complete',l,round(cost['total']['wall_s'],5),flush=True)
    bits=dict(input=precision(decoded,x),rhs=diag(cy,m,r,y),add=diag(add,m,r,x+y),plain=diag(mp,m,r*r,x*y),product=diag(prod,n,r,x*y))
    return dict(level=l,logq=math.log2(m),out_level=l-1,out_logscale=math.log2(r),times=times,noise=nt,bits=bits,fallback=cost['fallback'])
recs=[]
for l in levels:
    rec=trial(l)
    recs.append(rec)
    print('checked',l,rec['bits'],flush=True)
    (base/'rs-partial.json').write_text(json.dumps(recs,allow_nan=False))
result=dict(config=dict(N=N,LogQP=math.log2(f.Q*f.P),LogP=math.log2(f.P),LogScale=math.log2(r),MainWeight=128,EphemeralWeight=0,sigma=3.2),vector=hashlib.sha256(data).hexdigest(),slots=S,rows=recs,peak_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024)
with (base/'rs.json').open('x') as fp:json.dump(result,fp,allow_nan=False)
