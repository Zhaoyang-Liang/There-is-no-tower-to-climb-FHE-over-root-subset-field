"""Separated preparation, public-key shards, compiler shards, and full bootstrap.

No dense N*N embedding or multiplication tensor. Public keys and weights are
loaded one row/block at a time. This remains a seeded research implementation.
"""
import argparse,hashlib,json,math,multiprocessing,os,platform,random,sys,time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import mpmath as mp
import numpy as np
from scipy.sparse import save_npz,load_npz
from sympy import nextprime,isprime
from crt_ntt_ring import CRTNTTRing
from monomial_ring import MonomialRing
from structured_trace import StructuredTraceAlgebra
from diagnostic_bootstrap import encrypt,phase,set_worker_evaluator
from chebyshev_evaluator import ChebyshevPairEvaluator
from balanced_evaluator import polynomial_depth
from capacity_embedding import CapacityEmbedding,WeightFile
from packed_keys import write_rows,PackedKeyRows
from sparse_edge_compiler import SparseEdgeCompiler,sparse_transform_circuit
from staged_ciphertext import staged_refresh
from resource_sampler import ResourceSampler
from public_root_precision import extended_roots
from linear_weight_schedule import select_weight_scales,scales,top_modulus,entry_scale,validate_modulus_schedule


def sampler(seed,domain):
    value=int.from_bytes(hashlib.sha256(('%s:%s'%(seed,domain)).encode()).digest(),'big')
    return random.Random(value)

def gadget_count(Q,base):
    power=1;count=0
    while power<Q:power*=base;count+=1
    return count

def stats(x,heads):
    x=np.asarray(x)[heads];a=abs(x);maximum=float(max(a));rms=float(np.sqrt(np.mean(a*a)))
    return dict(max_complex_error=maximum,rms_complex_error=rms,
                max_precision_bits=-math.log2(maximum) if maximum else None,
                per_slot_complex_error=np.column_stack((x.real,x.imag)).tolist())


