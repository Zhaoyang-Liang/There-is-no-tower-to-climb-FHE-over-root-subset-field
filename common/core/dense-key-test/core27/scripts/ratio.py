"""Construct the public rational scale and modulus schedule for EvalMod.

All key levels are existing integral divisors of Q. All choices keep Q, q, P,
exit modulus and final bootstrap scale unchanged. Optional grid transfer
changes the internal phase modulus. The EvalMod
output scale can transfer rounding budget into the return projection. The scale
at entry is set in the public last forward diagonal during offline compilation.
"""
from dataclasses import dataclass
from functools import lru_cache
import rational127 as r
from forward129 import check
from giant import coefficients
import run_distributed_bootstrap as runner

@dataclass(frozen=True)
class Spec:
    mode:str
    width:int
    doubles:int
    degree:int
    exponents:tuple
    name:str
    bank:int=-1
    def polynomials(self,radius):
        return coefficients(radius,self.doubles,self.degree,runner.mp.mp.prec)

def boundary_bits(cfg):
    bits=int(cfg.get('coefficient_return',{}).get('margin_bits',24))
    check(24<=bits<=54,'return margin')
    return bits

def choose(cfg,mode,width,recipe='base'):
    g=int(cfg.get('flat',{}).get('guard',0))
    check(mode in ('paired','cosine','complex') and 0<=g<=10,'phase parameters')
    transfer=int(cfg.get('flat',{}).get('transfer',0))
    check(0<=transfer<=16,'transferred grid')
    if recipe=='base':
        check(g==0 and not transfer and boundary_bits(cfg)==24,'unmodified phase schedule requires guard zero')
        return Spec(mode,width,6,127,tuple(r.plans['carry']),recipe)
    if recipe=='wide119':
        ex=(53,55,54,52,51,52,50,48,47,46,45,44,43,99)
        check(cfg['m']==64 and mode=='complex' and width==8 and g==3 and transfer==12 and boundary_bits(cfg)==53,'grid redistribution')
        shifts=[2*x-y for x,y in zip(ex,ex[1:])]
        check(sum(shifts)==594 and min(shifts[:-1])>=32 and max(shifts[:-1])<=60 and shifts[-1]==-13,'wide sum')
        return Spec(mode,width,6,119,ex,recipe,1)
    if recipe=='rise119':
        # Only the final target need not divide or be below its input:
        # perform that public rational transition directly.
        ex=(52,54,53,52,51,51,50,48,47,46,45,43,42,90)
        check(cfg['m']==64 and mode=='complex' and width==8 and g==2 and transfer==10 and boundary_bits(cfg)==44,'terminal rise configuration')
        shifts=[2*x-y for x,y in zip(ex,ex[1:])]
        check(sum(shifts)==596 and min(shifts[:-1])>=32 and max(shifts[:-1])<=60 and shifts[-1]==-6,'rise sum')
        return Spec(mode,width,6,119,ex,recipe,1)
    plans={'adaptive':(6,127),'short':(7,63),'trim119':(6,119),'flex119':(6,119),'trim111':(6,111),
           'cos207':(5,207),'extra':(7,79),'tree119':(6,119),'tree127':(6,127),'tree71':(7,71)}
    doubles,degree=plans[recipe]
    bank=1 if recipe.startswith('tree') else -1
    if bank>=0:check(mode=='complex' and width==8,'tree variant requires complex width 8')
    ex=custom(mode,width,doubles,degree,g,46+boundary_bits(cfg),2 if bank>=0 or recipe=='flex119' else 14,transfer,bank)
    return Spec(mode,width,doubles,degree,ex,recipe,bank)

@lru_cache(None)
def custom(mode,width,doubles,degree,g,end=70,margin=14,transfer=0,bank=-1):
    # Public Jacobians are computed once, never during a timed evaluation.
    from sensitivity import allocate,gradients
    z=gradients(mode,width,doubles,degree,bank=bank)
    return tuple(allocate(z['rms_weight'],guard=g,end=end,margin=margin,transfer=transfer))

def schedule(cfg,spec):
    if cfg.get('phase_rns'):
        from phase_rns import levels
        return levels(cfg,spec)
    if spec.name=='base':return r.schedule(cfg,'carry')
    M0,Mend=r.checkpoints(cfg)[2:4]
    q=int(cfg['q']);D=runner.weight_scale(cfg,'backward',2)
    check(q==(1<<46)+15 and D==(1<<54)+159 and M0==q**15*D**3 and Mend==q**3*D**2,'boundary moduli')
    transfer=int(cfg.get('flat',{}).get('transfer',0))
    if transfer:M0=Mend<<(606-transfer)
    ex=spec.exponents
    h=spec.degree.bit_length()+spec.doubles
    g=int(cfg.get('flat',{}).get('guard',0))
    check(len(ex)==h+1 and ex[0]==50+g and ex[-1]==46+boundary_bits(cfg),'step count')
    shifts=[2*x-y for x,y in zip(ex,ex[1:])]
    check(sum(shifts)==606-transfer and min(shifts)>=(2 if spec.name=='flex119' or spec.bank>=0 else 14),'modulus drops')
    M=[M0]+[Mend<<sum(shifts[j:]) for j in range(1,h+1)]
    S=[runner.mp.sqrt(runner.mp.mpf(q)*D)*(1<<g)]+[1<<i for i in ex[1:-1]]+[q<<boundary_bits(cfg)]
    if transfer:S[0]=1<<(50+g)
    candidates=sorted({q**a*D**b for a in range(16) for b in range(4)})
    L=[min(k for k in candidates if k>=m) for m in M[:-1]]
    for i in range(h):
        check(int(cfg['Q'])%L[i]==0 and M[i]>M[i+1] and L[i]>=M[i],'rational level')
        check(abs(float(S[i]**2*runner.mp.mpf(M[i+1])/M[i]/S[i+1])-1)<1e-10,'rational scale')
        if i:check(M[i]%M[i+1]==0,'divisor chain')
    return M,S,L

def divisor_after_drop(cfg,M,old,pad):
    """Choose a divisor of the unchanged Q. For a large rescaling the
    relevant conversion factor is M[i+1]/K. Leave short drops unchanged.
    This is a numerical experiment, not a change of public-key parameters.
    """
    check(16<=pad<=48 and len(old)+1==len(M),'conversion headroom')
    Q=int(cfg['Q']);q=int(cfg['q'])
    E,E1,D=map(int,cfg['linear_weight_scales']['forward'])
    check(E==E1 and Q==q**15*D**4*E**2,'fixed divisor bank')
    cs=sorted({q**a*D**b*E**c for a in range(16) for b in range(5) for c in range(3)})
    L=[]
    for m,n,o in zip(M,M[1:],old):
        bound=n<<pad
        k=min(u for u in cs if u>=bound) if bound<=m else o
        check(Q%k==0 and k<=o and (k==o or k>=bound),'conversion divisor')
        L.append(k)
    return L
