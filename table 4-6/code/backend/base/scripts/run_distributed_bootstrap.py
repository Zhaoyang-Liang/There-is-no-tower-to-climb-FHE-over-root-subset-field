"""One resumable public operation per process, suitable for Slurm job arrays.

init and finish are private diagnostic operations. linear and evalmod never
read the secret key. Only locally generated bundle/checkpoint files are loaded.
"""
import argparse,json,math,os,pickle,sys,time,platform
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import numpy as np
import mpmath as mp
from crt_ntt_ring import CRTNTTRing
from monomial_ring import MonomialRing
from structured_trace import StructuredTraceAlgebra
from diagnostic_bootstrap import Cipher,encrypt,phase
from chebyshev_evaluator import ChebyshevPairEvaluator
from capacity_embedding import CapacityEmbedding,WeightFile
from packed_keys import PackedKeyRows
from resource_sampler import ResourceSampler

from message_constants import add_message_constant
from linear_weight_schedule import validate_modulus_schedule,validate_weight_scale,weight_scale
from run_streamed_bootstrap import sampler,stats

def save_pickle(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    temporary=path.with_suffix('.partial-%d'%os.getpid())
    with temporary.open('wb') as f:pickle.dump(value,f,protocol=4);f.flush();os.fsync(f.fileno())
    os.replace(temporary,path)

def load_pickle(path):
    with path.open('rb') as f:return pickle.load(f)

def operation_path(state,cycle,direction,stage,output):
    return state/('cycle-%d'%cycle)/direction/('stage-%d-output-%d.pkl'%(stage,output))

def input_range(A,c,s,q,J):
    ph=phase(A,c,s);phs=A.to_schur(ph)
    if max(abs(int(v)) for v in ph)>=q/8 or max(abs(int(v)) for v in phs)>=q/8:
        raise ValueError('Input phase range')
    lift=A.to_schur(c.c0+A.multiply(c.c1,s));wrap=(lift-phs)//q
    maximum=max(abs(int(v)) for v in wrap)
    if maximum>J:raise ValueError('Carry bound')
    return dict(max_wrap=maximum)


