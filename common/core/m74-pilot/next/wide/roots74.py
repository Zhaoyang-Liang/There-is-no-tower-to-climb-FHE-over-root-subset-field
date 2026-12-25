from sympy import isprime
def roots(bits,count,order):
    p=((1<<bits)-2)//order*order+1
    for j in range(count):
        while not isprime(p):p-=order
        for a in range(2,1000):
            w=pow(a,(p-1)//order,p)
            if all(pow(w,order//r,p)!=1 for r in (2,3,5)):break
        assert pow(w,order,p)==1 and all(pow(w,order//r,p)!=1 for r in (2,3,5))
        yield int(p),int(w)
        p-=order
PAIRS48=list(roots(48,48,300))

import os
if os.environ.get('RS_EDGE144')=='1':PAIRS48=[(p,pow(z,12,p)) for p,z in roots(48,48,3600)]
