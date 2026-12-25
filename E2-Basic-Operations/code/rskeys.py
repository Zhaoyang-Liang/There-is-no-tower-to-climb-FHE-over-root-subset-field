"""Generate only the public key and four relinearization rows for this public test."""
from check import *
import keymake as km
from keymake import Q,P,G,q,r,W,n,rows
import hashlib,subprocess
from multiprocessing import get_context
seed='five-v1/rs10/'+os.environ['SEED']
def secret():
    s=np.zeros(n,dtype=object)
    index=sampler(seed,'secret').sample(range(n),128)
    s[index[:64]]=1;s[index[64:]]=-1
    return s
def ring():
    A=MonomialRing(Even(74))
    A.schur.workers=48
    return A
def create(k):
    A=ring()
    A.schur.workers=8
    if k==rows:
        m=q*r**10
        a=km.mask(hashlib.sha256((seed+'/basic/public').encode()).digest(),m)
        b=A.normalize(err[k]-A.multiply(s,a,m),m)
        with (km.storage/'basic-pk').open('xb') as f:f.write(km.encode(b,m)+km.encode(a,m))
    else:
        u=hashlib.sha256((seed+f'/evk/213/{k}/mask').encode()).digest()
        a=km.mask(u,W)
        b=A.normalize(P*G**k*square+err[k]-A.multiply(s,a,W),W)
        packet=u+km.encode(b,W)
        with km.filename(213,k).open('xb') as f:f.write(packet+hashlib.sha256(packet).digest())
        assert km.valid(213,k)
    return k
if __name__=='__main__':
    assert Q%(q*r**9)==0 and 1721.99<math.log2(W)<1722.01
    km.storage.mkdir(mode=0o700)
    raw=subprocess.check_output([os.environ['ROOT']+'/final10/gaussian',seed+'/basic/keys',str(n),str(rows+1)])
    e=np.frombuffer(raw,np.int8).reshape(rows+1,n)
    assert 3.1<e.std()<3.3 and abs(e).max()<=19
    err=e.astype(object)
    s=secret()
    np.save(km.storage/"basic-sk.npy",s.astype(np.int8))
    A=ring()
    A.schur.workers=1
    square=A.multiply(s,s,Q)
    with get_context('fork').Pool(rows+1) as pool:
        print(pool.map(create,range(rows+1)))
    print('RS fixtures ready',round(math.log2(Q)),round(math.log2(P)),flush=True)
