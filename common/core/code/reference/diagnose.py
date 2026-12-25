"""Client-side precision measurements; the public evaluator does not read the secret."""
import runtime
runtime.build()
import argparse,json,math
import numpy as np
from pathlib import Path
from monomial_ring import MonomialRing
from crt_ntt_ring import CRTNTTRing
from capacity_embedding import CapacityEmbedding
from extended_diagnostic_embedding import ExtendedCapacityEmbedding
from run_distributed_bootstrap import load_pickle
from diagnostic_bootstrap import phase

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--bundle',type=Path,required=True);p.add_argument('--run',type=Path,required=True);a=p.parse_args()
    cfg=json.loads((a.bundle/'manifest.json').read_text());A=MonomialRing(CRTNTTRing(cfg['m']))
    E=ExtendedCapacityEmbedding(A) if cfg['compiler_precision']=='extended' else CapacityEmbedding(A)
    s=np.array(json.loads((a.bundle/'private/secret.json').read_text()),dtype=object);heads=cfg['message_heads'];q=int(cfg['q'])
    def decode(name):return E.decode(phase(A,load_pickle(a.run/name)['cipher'],s),q/cfg['t0'])[heads]
    x=np.load(a.bundle/'private/ideal.npy')[heads];x0=decode('input.pkl');x1=decode('bootstrap-1.pkl');y=decode('square-add.pkl');z=decode('bootstrap-2.pkl')
    rows=[]
    for label,err in [('Bootstrap 1 local',x1-x0),('Bootstrap 1 total',x1-x),('Square/add local',y-(x1*x1+.05)),('Square/add total',y-(x*x+.05)),('Bootstrap 2 local',z-y),('Bootstrap 2 total',z-(x*x+.05))]:
        maximum=float(max(abs(err)));rms=float(np.sqrt(np.mean(abs(err)**2)))
        rows.append(dict(name=label,maximum=maximum,rms=rms,minimum_bits=-math.log2(maximum),rms_bits=-math.log2(rms)))
    result=dict(m=cfg['m'],k=3,N=cfg['N'],S=cfg['S'],seed=cfg['seed'],rows=rows)
    (a.run/'precision.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
