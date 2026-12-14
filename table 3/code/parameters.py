"""Compute the parameters and public slot-selection count used in Table 3."""
import argparse,csv,json,math
from itertools import combinations
from pathlib import Path
import numpy as np
from sympy import nextprime

def parameters():
    m,k=64,3;N=math.comb(m,k);d=k*(m-k)
    q=int(nextprime(2**46));P=int(nextprime(2**144));p58=288230376151714523;p54=18014398509482143
    Q=q**15*p58**2*p54**4;G=3**80
    ell=0;power=1
    while power<Q:ell+=1;power*=G
    # Same fixed-point root ordering and Schur row norm criterion as the encoder.
    zeta=np.exp((2*np.arange(m)+1)*1j*np.pi/m);roots=zeta.copy()
    for _ in range(100):roots=zeta*np.exp(np.log(2-roots)/m)
    assert np.max(abs(roots**m-roots+2))<1e-10
    subsets=np.array(list(combinations(range(m),k)))
    V=roots[:,None]**np.arange(m);gram=V@V.conj().T
    z=roots[subsets];delta=(z[:,1]-z[:,0])*(z[:,2]-z[:,0])*(z[:,2]-z[:,1])
    minors=gram[subsets[:,:,None],subsets[:,None,:]]
    row_norm=np.sqrt(np.maximum(np.linalg.det(minors).real,0))/abs(delta)
    lookup={tuple(t):i for i,t in enumerate(subsets)}
    conjugate=np.array([lookup[tuple(sorted(m-1-t))] for t in subsets]);heads=np.arange(N)<conjugate
    S=int(np.sum(heads & (np.maximum(row_norm,row_norm[conjugate])<=384)))
    assert (N,d,S,ell)==(41664,183,3052,9)
    return dict(m=m,k=k,N=N,d=d,capacity=N//2,S=S,h=128,scale='q/16',G=str(G),gadget_rows=ell,degree=127,doublings=6,J=800,Schur_row_norm_cutoff=384,q=str(q),q_bits=q.bit_length(),p58=str(p58),p58_bits=p58.bit_length(),p54=str(p54),p54_bits=p54.bit_length(),Q=str(Q),Q_formula='q^15 * p58^2 * p54^4',P=str(P),P_description='Least prime above 2^144')
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,default=Path(__file__).resolve().parents[1]/'result');a=p.parse_args();a.output.mkdir(parents=True,exist_ok=True)
    result=parameters();(a.output/'parameters.json').write_text(json.dumps(result,indent=2)+'\n')
    columns=['m','k','N','d','capacity','S','h','scale','G','gadget_rows','degree','doublings']
    with (a.output/'table3.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow(columns);w.writerow([result[x] for x in columns])
    print('Computed Table 3: N=41664, capacity=20832, selected messages=3052, gadget rows=9.')
if __name__=='__main__':main()
