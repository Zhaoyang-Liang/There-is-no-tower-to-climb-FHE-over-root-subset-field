"""Atomic, local checkpoints of public ciphertext computations.

Only load files created by this experiment in its immutable bundle. Pickle is
used for exact Python integers, never for importing external result files.
"""
import os,pickle
from pathlib import Path

def cached_call(function,args,path):
    if path is None:return function(args)
    path=Path(path)
    if path.exists():
        with path.open('rb') as f:return pickle.load(f)
    result=function(args)
    path.parent.mkdir(parents=True,exist_ok=True)
    temporary=path.with_suffix('.partial-%d'%os.getpid())
    with temporary.open('xb') as f:
        pickle.dump(result,f,protocol=4)
        f.flush();os.fsync(f.fileno())
    os.replace(temporary,path)
    return result
