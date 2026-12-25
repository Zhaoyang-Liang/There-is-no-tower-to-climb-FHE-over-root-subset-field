"""Public-weight grids with matching, explicitly recorded rescale divisors."""
import json,math
from pathlib import Path


def select_weight_scales(q,m,requested_bits):
    from sympy import nextprime
    if set(requested_bits)!={'forward','backward'}:raise ValueError('Both directions are required')
    out={}
    for direction,values in requested_bits.items():
        if len(values)!=3 or any(type(v) is not int or not 0<=v<=16 for v in values):
            raise ValueError('Each axis needs an integer requested increment between 0 and 16')
        out[direction]=[]
        for bits in values:
            p=q if bits==0 else int(nextprime(q<<bits))
            while (pow(m,m,p)*pow(2,m-1,p)-pow(m-1,m-1,p))%p==0:
                if bits==0:raise ValueError('Base modulus is ramified')
                p=int(nextprime(p))
            out[direction].append(str(p))
    return out


def scales(cfg):
    q=int(cfg['q']);values=cfg.get('linear_weight_scales')
    if values is None:
        old=cfg.get('linear_weight_extra_bits',{'forward':[0,0,0],'backward':[0,0,0]})
        if any(any(v) for v in old.values()):raise ValueError('Even-factor r84 schedule is unsupported')
        values={direction:[str(q)]*3 for direction in ('forward','backward')}
    if set(values)!={'forward','backward'}:raise ValueError('Both linear directions are required')
    out={}
    for direction,v in values.items():
        if len(v)!=3:raise ValueError('Exactly three axes are required')
        out[direction]=[int(x) for x in v]
        if any(x<q for x in out[direction]):raise ValueError('Public weight scales must be at least q')
    return out


def weight_scale(cfg,direction,stage):
    if direction not in ('forward','backward') or stage not in range(3):raise ValueError('Unknown linear axis')
    return scales(cfg)[direction][stage]


def entry_scale(cfg,entry):
    direction,stage=entry['name'].split('-')[:2]
    return weight_scale(cfg,direction,int(stage))


def top_modulus(cfg):
    exponent=int(cfg['depth'])+2-6
    if exponent<0:raise ValueError('Insufficient depth for six public axes')
    return int(cfg['q'])**exponent*math.prod(x for row in scales(cfg).values() for x in row)


def validate_modulus_schedule(cfg):
    if int(cfg['Q'])!=top_modulus(cfg):raise ValueError('Top modulus does not cover the rescale divisors')
    small=math.factorial(max(4,2*(cfg['m']-cfg.get('k',3))-2))
    if math.gcd(int(cfg['Q'])*int(cfg['special']),small)!=1:
        raise ValueError('Moduli are incompatible with Toom factorial inverses')


def validate_weight_scale(root,entry,cfg):
    info=json.loads((Path(root)/'weights'/(entry['name']+'.json')).read_text())
    expected=entry_scale(cfg,entry)
    actual=int(info.get('public_weight_scale',cfg['q']))
    if actual!=expected:raise ValueError('Public weight grid differs from the rescale divisor: '+entry['name'])
    return expected
