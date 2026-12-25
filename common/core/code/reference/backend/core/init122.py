from axis import *
from remaining import flow,names
from kernels import ensure_primes,residues,reconstruct,build_cpp,header,arr,integer,word
from numerical import relinearize as old_relin
from math import comb,prod
from time import monotonic
from collections import OrderedDict,Counter
from types import MethodType
from pathlib import Path
from contextlib import contextmanager
HERE=Path(__file__).resolve().parent
MiB=1<<20

def make(root):
    return build(root,threads=4,group=2,tile=1,width=3 if read(root/'manifest.json')['m']==8 else 15,
        preload=False,reuse_plans=False,trace_spectra=False,key_spectra=False,transpose=False,
        degree_maps=False,select_merge=True)


def levels(cfg):
    M=int(cfg['Q'])
    for dr,i,_,_ in flow:
        yield M
        M//=int(cfg['q'])**(cfg['depth']-6) if dr=='evalmod' else runner.weight_scale(cfg,dr,i)
    check(M==int(cfg['q'])**2,'modulus schedule')


