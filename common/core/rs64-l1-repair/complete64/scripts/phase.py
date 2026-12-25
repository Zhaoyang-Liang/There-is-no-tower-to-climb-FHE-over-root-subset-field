"""Build variants of the authors' immutable rational EvalMod, offline.
Share every primitive and scale. The only circuit difference in cosine is a
quarter-period input offset and one even polynomial plus six squarings.
"""
import inspect
from functools import lru_cache
import rational127
from kernel_adapter import change

@lru_cache(None)
def evaluator(mode,profile=False,width=8):
    assert mode in ('paired','cosine') and width in (4,6,8,10,12,14,16)
    src=inspect.getsource(rational127.evaluate)
    src=change(src,"        if cfg['m']==64:print('product',tag,len(op.profile),op.profile[-1],flush=True)",'')
    if not profile:
        src=change(src,'        t=monotonic()','')
        src=change(src,'        t1=monotonic();adj=op.sq(z2,k);t2=monotonic()','        adj=op.sq(z2,k)')
        src=src[:src.index('        op.profile.append(')]+src[src.index('        return [ci(z,n) for z in out]'):]
    src=change(src,'n<8 and',f'n<{width} and')
    src=change(src,'width=min(8,max(2,pivot//2))',f'width=min({width},max(2,pivot//2))')
    if mode=='cosine':
        # Scale is sqrt(q*D) at F3. ev.add_const would use q instead.
        src=change(src,'    cache={1:[inputs[i] for i in range(2)]}',"""    offset=nearest(-mp.mpf(S[0])/(4*ev.evalmod_radius))*A.one
    cache={1:[runner.Cipher(A.normalize(inputs[i].c0+offset,M[0]),inputs[i].c1,M[0]) for i in range(2)]}""")
        begin=src.index('    s,c=[solve')
        end=src.index('    check(all(x.modulus==M[-1]')
        src=src[:begin]+"""    cos=coefficients(ev.evalmod_radius,cfg['r'],127,mp.mp.prec)[1]
    y=solve(cos,7)
    cache.clear()
    y=[mov(x,7) for x in y]
    for j in range(7,13):
        y=mul([(y,y)],twice=True)
        # Exact rounded constant at the new output level. No multiplication
        # or level is needed to subtract it.
        y=[runner.Cipher(A.normalize(x.c0-S[j+1]*A.one,M[j+1]),x.c1,M[j+1]) for x in y]
    result=dict(enumerate(y))
"""+src[end:]
    namespace=dict(vars(rational127));exec(compile(src,'rational-'+mode+'.py','exec'),namespace)
    return namespace['evaluate']

