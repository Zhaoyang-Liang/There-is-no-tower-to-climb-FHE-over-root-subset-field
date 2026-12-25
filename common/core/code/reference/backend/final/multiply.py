from integrated124 import *
from message_constants import add_message_constant
def multiply129(op,cfg,c):
    ev=op.ev;A=ev.A;q=int(cfg['q']);t=cfg['t0']
    check(c.modulus==q*q and cfg['project_undeclared_slots'],'scale')
    prod=Products(op)
    M,z=prod.raw([(c,c)],False)
    # (q/t)^2 * t / q = q/t. Apply t before rescaling so the rounding term is not amplified by t.
    a=A.normalize(z*t,M)
    correction=prod.sq(a[:,2],M)
    xy=A.normalize(a[:,:2]+correction,M)[0]
    prod.sq.clear()
    sq=ev.rescale(runner.Cipher(xy[0],xy[1],M),q)
    E=runner.CapacityEmbedding(A)
    out=add_message_constant(ev,sq,E,cfg['message_heads'],0.05,t)
    return out
