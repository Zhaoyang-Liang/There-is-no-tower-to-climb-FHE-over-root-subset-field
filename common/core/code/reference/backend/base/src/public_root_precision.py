"""Optional extended precision for public root interpolation, on capable hosts."""
import numpy as np

def extended_roots(m):
    if np.finfo(np.longdouble).nmant<=52:
        raise RuntimeError('This host has no extended numpy floating point')
    pi=np.longdouble('3.1415926535897932384626433832795028841971693993751')
    zeta=np.exp((2*np.arange(m,dtype=np.longdouble)+1)*np.clongdouble(1j)*pi/m)
    roots=zeta.copy()
    for _ in range(100):roots=zeta*np.exp(np.log(2-roots)/m)
    return roots

def inverse_root_vandermonde(roots):
    m=len(roots)
    inverse=roots[None,:]**np.arange(m-1,-1,-1)[:,None]
    inverse[0]-=1
    return inverse/(m*roots[None,:]**(m-1)-1)
