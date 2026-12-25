"""Drop-in symmetric input kernel for dot products; independent prime bound for each lane."""
from init122 import *
from numerical import dispatch
from trace122 import SHARED,U121
from axes122 import Joint
from relin122 import Square
import tempfile

def dot122():
    text=(SHARED/'fusion/dot.cpp').read_text()
    text=text.replace('#include "planned_subset64.cpp"','#include "planned_subset64.cpp"\n#include "cubes.hpp"\n#include "symblocks.hpp"')
    text=text.replace('sym_transform(b,S,n,p,omega);','symlayer::transform(b,n,p,omega);').replace('U(1)<<61','U(1)<<60')
    fast=(SHARED/'axis_round/adaptive/fast.cpp').read_text()
    text+='\n'+fast[fast.index('extern "C" int tensor_block'):fast.index('// Spectra generated')]
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'dot122.cpp'
        path.write_text(text)
        lib=build_cpp(path,flags=('-I',str(U121)))
    lib.tensor_block.argtypes=[integer,arr,arr,integer,arr,integer,integer,arr]
    return lib

class Products:
    def __init__(self,joint,library=None):
        self.ev=joint.ev
        self.lib=library or dot122()
        self.sq=Square(self.ev,loader=joint.load)
        self.count=Counter()
        self.profile=[]
    def raw(self,terms,pair):
        check(terms and (not pair or len(terms)==1),'empty dot product')
        ev=self.ev;A=ev.A
        M=min(min(x.modulus,y.modulus) for x,y in terms)
        mode=2 if pair else int(all(x is y for x,y in terms))
        data=[];bound=0
        for x,y in terms:
            check(x.modulus%M==0 and y.modulus%M==0,'level')
            a=A.normalize([x.c0,x.c1],M)
            b=a if mode==1 else A.normalize([y.c0,y.c1],M)
            data.extend(a)
            if mode!=1:data.extend(b)
            u,v=(max(abs(int(t)) for t in x.flat) for x in (a,b))
            bound+=36*64*2*A.n*(u*u+v*v if pair else u*v)
        ps=ensure_primes(A,max(1,bound))
        raw=residues(data,ps)
        k=2 if pair else 1
        z=np.empty((len(ps),3*k*A.n),dtype=np.uint64)
        dispatch(ev,ps,lambda p,w,j,n:self.lib.tensor_block(A.m,p,w,n,raw[j:],len(terms),mode,z[j:]),ev.eval_workers)
        z=A.normalize(A.from_schur(reconstruct(z,ps,max(1,bound),M).reshape(k*3,A.n)),M).reshape(k,3,A.n)
        self.count[('dot','square','double')[mode]]+=1
        return M,z

    def apply(self,lanes,pair=False):
        # lanes contains one product sum per independent ciphertext. No cross-lane addition.
        ev=self.ev;A=ev.A
        t=monotonic()
        z=[self.raw(x,pair) for x in lanes]
        M=z[0][0]
        check(all(level==M for level,_ in z),'mixed-level joint product')
        a=np.concatenate([row for _,row in z],axis=0)
        t1=monotonic()
        correction=self.sq(a[:,2],M)
        t2=monotonic()
        self.profile.append(dict(bits=M.bit_length(),lanes=len(lanes),terms=len(lanes[0]),rows=len(a),dot=t1-t,ks=t2-t1))
        out=A.normalize(a[:,:2]+correction,M)
        return [ev.rescale(runner.Cipher(x,y,M)) for x,y in out]


