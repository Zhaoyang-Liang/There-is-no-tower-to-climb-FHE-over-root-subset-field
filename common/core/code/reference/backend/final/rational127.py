"""Exact integer rational transitions for the public EvalMod circuit. No client information."""
from integrated124 import *
from schedule import checkpoints
from giant import coefficients,trim,nearest,factor_chebyshev
from relin122 import Square
from pathlib import Path
work=Path(__file__).resolve().parent
plans={'front':[50,54,52,50,49,47,46,45,44,43,42,41,39,46]}
plans['carry']=[50,55,53,52,51,50,49,46,46,45,44,43,42,70]
def rn(a,d):
    return (a+d//2)//d
def schedule(cfg,tag):
    ex=plans[tag];M0,Mend=checkpoints(cfg)[2:4]
    q=int(cfg['q']);D=runner.weight_scale(cfg,'backward',2)
    assert q==(1<<46)+15 and D==(1<<54)+159 and M0==q**15*D**3 and Mend==q**3*D**2
    shifts=[2*a-b for a,b in zip(ex,ex[1:])]
    assert sum(shifts)==606 and min(shifts)>=14
    M=[M0]+[Mend<<sum(shifts[i:]) for i in range(1,14)]
    S=[runner.mp.sqrt(runner.mp.mpf(q)*D)]+[1<<i for i in ex[1:-1]]+[q<<(ex[-1]-46)]
    # Use existing square key at a nearby divisor of Q. Never ask the key loader to use M[i] directly.
    candidates=sorted({q**a*D**b for a in range(16) for b in range(4)})
    L=[min(u for u in candidates if u>=m) for m in M[:-1]]
    for i in range(13):
        check(int(cfg['Q'])%L[i]==0 and M[i]>M[i+1],'key level')
        check(abs(float(S[i]**2*runner.mp.mpf(M[i+1])/M[i]/S[i+1])-1)<1e-10,'scale relation')
        if i:check(M[i]%M[i+1]==0,'nested tails')
    return M,S,L
def evaluate(joint,cfg,inputs,tag):
    op=Products(joint);ev=op.ev;A=ev.A
    op.sq=Square(ev,limit=3<<30,loader=joint.load)
    mp=runner.mp; M,S,L=schedule(cfg,tag)
    check(len(inputs)==2 and all(c.modulus==M[0] for c in inputs.values()),'F3 input')
    def ci(z,m):return runner.Cipher(A.normalize(z[0],m),A.normalize(z[1],m),m)
    def vec(c):return np.stack([c.c0,c.c1])
    def mov(c,l):
        i=M.index(c.modulus)
        check(i<=l,'cannot move up')
        if i==l:return c
        if i==0:
            # choose integer multiplier before switching to target; its ratio error is <= M_l/(2M_0)
            u=nearest(mp.mpf(S[l])*M[0]/(S[0]*M[l]))
            return ci(rn(vec(c)*(u*M[l]),M[0]),M[l])
        g=math.gcd(S[i],S[l])
        check(M[i]*(S[l]//g)%(M[l]*(S[i]//g))==0,'alignment')
        return ci(rn(vec(c)*(S[l]//g),S[i]//g),M[l])
    def add(x,y,sign=1):
        l=max(M.index(x[0].modulus),M.index(y[0].modulus))
        return [ci(vec(mov(u,l))+sign*vec(mov(v,l)),M[l]) for u,v in zip(x,y)]
    def mul(terms,pair=False,twice=False):
        l=max(M.index(x[0].modulus) for t in terms for x in t);m=M[l];n=M[l+1];k=L[l]
        t=monotonic()
        def one(i):
            ts=[]
            for x,y in terms:
                a=mov(x[i],l);b=a if x is y else mov(y[i],l)
                ts.append((a,b))
            return op.raw(ts,pair)[1]
        raw=np.concatenate([one(0),one(1)],axis=0)
        if pair:raw[0::2]*=2
        elif twice:raw*=2
        raw=A.normalize(raw,m)
        # z0 + z1*s + z2*s^2 mod m. Round only z2 to k, then join the two terms before rounding to n.
        z2=A.normalize(rn(raw[:,2]*k,m),k) if k!=m else raw[:,2]
        t1=monotonic();adj=op.sq(z2,k);t2=monotonic()
        if k==m:out=rn((raw[:,:2]+adj)*n,m)
        else:
            g=math.gcd(k,m)
            out=rn((raw[:,:2]*(k//g)+adj*(m//g))*n,m*(k//g))
        op.profile.append([l,round(t1-t,3),round(t2-t1,3),round(monotonic()-t2,3)])
        if cfg['m']==64:print('product',tag,len(op.profile),op.profile[-1],flush=True)
        return [ci(z,n) for z in out]
    cache={1:[inputs[i] for i in range(2)]}
    def scalar(a,l):
        return [runner.Cipher(nearest(S[l]*a)*A.one,np.zeros(A.n,dtype=object),M[l]) for _ in range(2)]
    def basis(j):
        if j in cache:return cache[j]
        if j==2:a=b=1
        elif j%2:a=j//2;b=j-a
        else:a=2*(j//4);b=j-a
        x=mul([(basis(a),basis(b))],twice=True)
        l=M.index(x[0].modulus)
        check(l==(j-1).bit_length(),'basis')
        cache[j]=add(x,basis(abs(a-b)) if a!=b else scalar(1,l),-1)
        return cache[j]
    def linear(poly):
        terms=[(i,a,basis(i)) for i,a in enumerate(poly) if i and a]
        if not terms:return scalar(poly[0],0)
        l=max(M.index(y[0].modulus) for _,_,y in terms)
        m=M[l];n=M[l+1]
        def lane(j):
            z=np.zeros((2,A.n),dtype=object)
            z[0]=nearest(mp.mpf(S[l+1])*m*poly[0]/n)*A.one
            for i,a,y in terms:
                x=y[j];h=M.index(x.modulus)
                if h==0 and l>0:x=mov(x,l);h=l
                check(x.modulus%m==0,'linear')
                z+=nearest(mp.mpf(S[l+1])*m*a/(n*S[h]))*vec(x)
            return ci(rn(A.normalize(z,m)*n,m),n)
        return [lane(0),lane(1)]
    def solve(poly,depth):
        poly=trim(poly);n=len(poly)-1
        if n==0 or (n<8 and (n-1).bit_length()+1<=depth):return linear(poly)
        pivot=1<<(depth-1);terms=[]
        if n>=pivot:
            hi,poly=factor_chebyshev(poly,pivot)
            terms.append((basis(pivot),solve(hi,depth-1)))
        width=min(8,max(2,pivot//2))
        while len(poly)>width:
            i=(len(poly)-1)//width*width
            hi,poly=factor_chebyshev(poly,i)
            terms.append((basis(i),linear(hi)))
        low=linear(poly)
        return add(mul(terms),low) if terms else low
    s,c=[solve(poly,7) for poly in coefficients(ev.evalmod_radius,cfg['r'],127,mp.mp.prec)]
    cache.clear()
    s,c=[[mov(x,7) for x in v] for v in (s,c)]
    for i in range(5):
        z=mul([(s,c)],pair=True)
        s,c=z[0::2],z[1::2]
    result=dict(enumerate(mul([(s,c)],twice=True)))
    check(all(x.modulus==M[-1] for x in result.values()),'end modulus')
    op.sq.clear()
    return result,dict(profile=op.profile,cache=dict(op.sq.stats),exponents=plans[tag],key_bits=[k.bit_length() for k in L])