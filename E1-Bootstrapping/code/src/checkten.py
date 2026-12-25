from check import *
from keymake import cfg,base,q,r
from chainstats import stats
from run_distributed_bootstrap import load_pickle,Cipher
from words import unpacked
from hashlib import sha256
A=MonomialRing(Even(74));A.schur.workers=2
E=ExtendedCapacityEmbedding(A)
s=np.array(json.loads((base/'private/secret.json').read_text()),object)
h=np.asarray(cfg['message_heads']);z=np.load(base/'private/ideal.npy')[h].astype(np.clongdouble)
def decode(c,scale):return E.decode(phase(A,c,s),np.longdouble(scale))[h]
vec=Path('../input.c128').read_bytes()
assert z.astype('<c16').tobytes()==vec and len(set(z))==32412
a=decode(load_pickle(base/'input.pkl')['cipher'],q)
u,v=unpacked(np.load('output.npy',allow_pickle=False)[0])
w=decode(Cipher(u,v,q*r**10),r)
Path('accuracy.json').write_text(json.dumps(dict(vector=sha256(vec).hexdigest(),input=stats(a-z),final=stats(w-z))))
