"""Pair equal-level BSGS nodes across input lanes. Only the square-key pass is shared."""
from products122 import *
from axes122 import reference,initial,layout_flow
from inputs122 import attach
from giant import nearest,factor_chebyshev,trim,coefficients

def twin(op,inputs):
    ev=op.ev;cfg=ev.cfg;A=ev.A
    step=ev.step;degree=cfg['degree'];rounds=cfg['r']
    check(not ev.shift and not cfg['asin_degree'] and degree==127 and rounds>0 and step>=2,'not paired BSGS')
    check(sorted(inputs)==[0,1] and inputs[0].modulus==inputs[1].modulus,'lanes')
    c=[inputs[0],inputs[1]];cache={1:c}
    def scalar(v,s):return [ev.scalar(x,s) for x in v]
    def add(x,y):return [ev.add(a,b) for a,b in zip(x,y)]
    def dot(terms,pair=False):
        return op.apply([[(x[l],y[l]) for x,y in terms] for l in (0,1)],pair)
    def basis(j):
        if j not in cache:
            lo=j//2
            twice=scalar(dot([(basis(lo),basis(j-lo))]),2)
            cache[j]=add(twice,scalar(c,-1)) if j%2 else [ev.add_const(t,-1) for t in twice]
        return cache[j]
    def linear(poly):
        q=ev.q
        pairs=[(nearest(q*a),basis(i)) for i,a in enumerate(poly) if i and a]
        if not pairs:return [runner.Cipher(nearest(q*poly[0])*A.one,np.zeros(A.n,dtype=object),t.modulus) for t in c]
        def lane(l):
            M=min(y[l].modulus for _,y in pairs)
            x=nearest(q*q*poly[0])*A.one
            y=np.zeros(A.n,dtype=object)
            for a,t in pairs:
                x+=a*t[l].c0;y+=a*t[l].c1
            return ev.rescale(runner.Cipher(A.normalize(x,M),A.normalize(y,M),M))
        return [lane(0),lane(1)]
    def solve(poly,depth):
        poly=trim(poly);n=len(poly)-1
        if n==0 or (n<step and (n-1).bit_length()+1<=depth):return linear(poly)
        check(n<1<<depth,'degree')
        split=1<<(depth-1)
        products=[]
        if n>=split:
            high,poly=factor_chebyshev(poly,split)
            products.append((basis(split),solve(high,depth-1)))
        width=min(step,1+split//2)
        while len(poly)>width:
            pivot=((len(poly)-1)//width)*width
            block,poly=factor_chebyshev(poly,pivot)
            products.append((basis(pivot),linear(block)))
        low=linear(poly)
        return add(dot(products),low) if products else low
    sine,cosine=[solve(a,degree.bit_length()) for a in coefficients(ev.evalmod_radius,rounds,degree,runner.mp.mp.prec)]
    cache.clear()
    M=min(x.modulus for x in sine+cosine)
    sine=[ev.reduce(x,M) for x in sine]
    cosine=[ev.reduce(x,M) for x in cosine]
    for i in range(rounds-1):
        z=dot([(sine,cosine)],True)
        sine,cosine=scalar(z[0::2],2),z[1::2]
    return dict(enumerate(scalar(dot([(sine,cosine)]),2)))


