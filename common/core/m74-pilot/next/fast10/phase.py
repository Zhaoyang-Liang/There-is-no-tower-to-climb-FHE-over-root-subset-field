"""Run once on the same F3 result per backend. No output or hashing inside timers."""
from run import *
from collections import Counter
import resource
from types import SimpleNamespace
import residues74
import gc

def fingerprint(a):
    return hashlib.sha256(memoryview(np.ascontiguousarray(a))).hexdigest()

def write(name,obj):
    path=run/'results'/(name+'.json')
    temp=path.with_suffix('.draft')
    temp.write_text(json.dumps(obj,indent=2,allow_nan=False))
    temp.replace(path)

def phase_input():
    return restore('front')['y']

def public_plan():
    slots=[]
    for j,k in enumerate(op.L):
        p=op.joined.plans[k]
        assert p.T%M[j]==0 and (j==12 or p.T%M[j+1]==0)
        assert len(p.ps)<=32 and p.d<=4
        slots.append(dict(level=j,native=p.count,projection=len(p.ps),rows=p.d,
                          guard=math.log2(p.T/(p.n*p.b)),m=math.log2(p.m),n=math.log2(p.n),k=math.log2(k)))
    return slots

def probe_digits():
    from joint74 import Joined
    from split_rns import digits
    ev.sq=__import__('boot10').Key()
    op.spec=NS(name='wide119',mode='complex')
    for k in op.L:
        d=op.switch_plan(k)[0]
        op.rowplans[k]=NS(d=d,bound=d*(min(k,G)//2),prior=d,wide=False)
    op.joined=Joined(op,32)
    data=public_plan()
    rnd=np.random.default_rng(20261223)
    tests=[]
    for i,k in enumerate(op.L):
        p=op.joined.plans[k]
        ps=op.native_map[M[i]]
        a=np.stack([rnd.integers(0,m,(1,N),dtype=np.uint64) for m in ps])
        # Include zero, small signed values and upper residues, in addition to a uniform test.
        for t,m in enumerate(ps):a[t,0,:6]=[0,1,2,m-1,m-2,17]
        before=op.stats['digit_fallbacks']
        _,v=digits(op,a,i,-1 if i==0 else 1,compare=True)
        assert op.stats['digit_fallbacks']==before
        tests.append(dict(level=i,rows=p.d,checked=v.size))
        print(i,p.d,len(ps),len(p.ps),v.size,flush=True)
    # Force an ambiguity near the centered boundary. The fallback must return the exact limbs.
    m=M[0];ps=op.native_map[m];item=op.joined.plans[op.L[0]]
    a=np.zeros((len(ps),1,N),np.uint64)
    a[:,0,0]=[(m//2)%p for p in ps]
    before=op.stats['digit_fallbacks']
    _,v=digits(op,a,0,1,compare=True)
    assert op.stats['digit_fallbacks']==before+1
    w=op.linear([(1,op.recover(a,ps,m//2,m))],op.L[0],num=op.L[0],den=m)
    assert np.array_equal(v,op.rns(op.digits(w,item.d),item.ps))
    write('digits',dict(plan=data,tests=tests,ambiguous_checked=v.size,stats=dict(op.stats)))

def checkpoints(states,native):
    ctr=Counter();checks=[]
    for x in states:
        l=x.l
        if l==13:z=x.data
        elif native:
            z=x.data
        else:
            z=op.linear([(1,x.data)],12*M[l]+1)
            op.basis(z,True)
            z=op.rns(z,plan['bases'][l])
        assert z.shape[-2 if l==13 else -1]==N
        ctr[l]+=1
        checks.append(dict(level=l,position=ctr[l],shape=list(z.shape),hash=fingerprint(z)))
    assert len(checks)==19 and len(ctr)==13
    return checks

def run_phase(method):
    native=method=='native'
    assert native or method=='integer'
    assert not (run/'results'/(method+'.json')).exists()
    y=phase_input()
    yhash=fingerprint(y)
    io=stamp()
    relin()
    kry=stamp()
    states=[]
    optplan=[]
    if native:
        flow=residues74.prepare()
        optplan=public_plan()
        batch=flow.batch
        def capture(*args,**kw):
            a=batch(*args,**kw);states.extend(a)
            return a
        flow.batch=capture
    else:
        # Full independent lifted CRT products, without any of the native bases.
        op.native_map={}
        flow=None
        mul=op.mul
        def observe(*args,**kw):
            a=mul(*args,**kw);states.append(a)
            return a
        op.mul=observe
    gc.collect()
    op.product_info.clear()
    op.stats.clear()
    setup=stamp()
    print(method,'ready',diff(kry,setup),flush=True)
    t=stamp()
    v=Pair(op.linear([(2,y)],M[0]),0)
    if native:v=flow.enter(v)
    v=factor_program.evaluate(op,flow,v)
    marks=[stamp()]
    for j in range(6):
        if native:
            v=flow.mul([(v,v)])
            states.append(v)
        else:v=op.mul([(v,v)])
        marks.append(stamp())
    assert v.l==13
    z=op.offset(v,-int(op.S[-1])).data
    end=stamp()
    stage=diff(t,end)
    print(method,'measured',stage,flush=True)
    phases=[dict(part=label,**diff(a,b0)) for label,a,b0 in zip(['polynomial']+['square'+str(j) for j in range(1,7)]+['offset'],[t]+marks,marks+[end])]
    profile=op.product_info.copy()
    assert len(profile)==(13 if native else 19)
    raw=dict(op.stats)
    peaks=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    trace=checkpoints(states,native)
    result=dict(backend=method,front=yhash,output=fingerprint(z),loaded=diff(io,kry),prepared=diff(kry,setup),
        timing=stage,parts=phases,profile=profile,steps=trace,stats=raw,rss_kib=peaks,plans=optplan)
    assert fingerprint(y)==yhash
    if native:
        result['bank']=op.bank.detail
        result['public_bytes']=sum(x.nbytes for x in op.native_split.keys.values())
    # Validation and persistence are outside the measured section.
    name='eval' if native else 'oracle'
    if native:
        records.extend(dict(kind='online',stage='EvalMod',**a) for a in phases)
        records.append(dict(kind='offline',stage='EvalMod',part='expand_relin',**result['loaded']))
        records.append(dict(kind='offline',stage='EvalMod',part='public_spectra',**result['prepared']))
    save(name,y=z)
    write(method,result)
    print('result',len(trace),result['output'],flush=True)
def compare():
    a,c1=[json.loads((run/'results'/(n+'.json')).read_text()) for n in ['integer','native']]
    assert a['front']==c1['front']
    unequal=[(x['level'],x['position']) for x,y in zip(a['steps'],c1['steps']) if x!=y]
    print('mismatched checkpoints',unequal,flush=True)
    assert len(a['steps'])==len(c1['steps'])==19 and not unequal
    v=restore('oracle')['y']
    w=restore('eval')['y']
    assert v.shape==w.shape and v.shape[:-1]==(2,2,N)
    mismatch=int(np.count_nonzero(np.any(v!=w,axis=-1)))
    assert mismatch==0 and a['output']==c1['output']==fingerprint(v)
    write('verified',dict(mismatches=mismatch,coefficients=4*N,products=len(a['steps']),
        input=a['front'],output=a['output'],gain=a['timing']['wall_s']/c1['timing']['wall_s']))
    print('equal',4*N,flush=True)
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='digits':probe_digits()
    elif mode=='compare':compare()
    else:run_phase(mode)
