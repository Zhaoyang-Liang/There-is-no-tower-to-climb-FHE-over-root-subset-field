from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from common import load_layer,runner,check_equal,libraries,Fused,REF
from session import FixedSession,build as old
from kernels import ensure_primes,build_cpp,integer,word,header,arr,residues,reconstruct
import numpy as np
from time import monotonic
import json
