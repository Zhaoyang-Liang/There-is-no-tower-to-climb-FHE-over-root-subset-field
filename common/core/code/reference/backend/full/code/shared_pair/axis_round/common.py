from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'fusion'))
from pipeline import Fused,libraries,REF,runner
def check_equal(a,b):
    import numpy as np
    assert a.modulus==b.modulus and np.array_equal(a.c0,b.c0) and np.array_equal(a.c1,b.c1)
def load_layer(root,cfg,dr,i):
    import numpy as np
    return {(e['output'],e['input']):tuple(np.asarray(z,dtype=object) for z in runner.WeightFile(root/'weights'/e['name'])) for e in cfg['stages'][dr][i]}
