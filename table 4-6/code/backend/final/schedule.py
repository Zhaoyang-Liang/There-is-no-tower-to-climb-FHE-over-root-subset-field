import math
def checkpoints(cfg):
    q=int(cfg['q']);D=int(cfg['linear_weight_scales']['backward'][2]);M=int(cfg['Q']);out=[]
    steps=[int(x) for x in cfg['linear_weight_scales']['forward']]+[D*q**(cfg['depth']-7)]+[int(x) for x in cfg['linear_weight_scales']['backward'][:2]]+[q]
    for d in steps:
        assert M%d==0
        M//=d;out.append(M)
    assert M==q*q
    return out
