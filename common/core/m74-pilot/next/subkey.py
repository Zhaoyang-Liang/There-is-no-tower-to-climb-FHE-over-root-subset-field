"""The second relin digit can use a shorter product. No keys are generated."""
import math,numpy as np
from relins import project
def key(op,item,K,lib,F,parallel):
    ps=item.ps;Q=int(K);G=int(op.ev.base);n=int(op.N)
    assert item.d==2 and G<Q<G**2
    scale=384*n*6*op.convert.row_sum;lo=G//2;hi=(Q//2+G//2)//G
    assert item.b==scale*2*lo and item.T==math.prod(ps)
    t=len(ps);R=1
    while t>1:
        r=R*ps[t-1]
        b=scale*(lo+r*hi)
        if item.T<(item.n*b<<op.joined.margin):break
        t-=1;R=r
    item.short=t;item.b=scale*(lo+R*hi)
    assert t>=item.count and item.T>=(item.n*item.b<<op.joined.margin)
    item.guard_bits=math.log2(item.T/(item.n*item.b))
    # The first key row is projected at T. The second is projected at T/R.
    low=project(op,K,1,ps)
    raw=op.ev.sq;width=int(raw.metadata['width']);count=2*n
    tmp=np.zeros((count,8*(width//8+1)),np.uint8)
    tmp[:,:width]=op.engine.raw[raw.path][count*width:2*count*width].reshape(count,width)
    u=item.T//R
    z=op.linear([(1,tmp.view(np.uint64))],u,num=u,den=Q*op.ev.ks_special_prime)
    high=op.rns(op.linear([(R,z)],item.T),ps[:t]).reshape(t,2,n)
    buf=np.empty((len(ps),2,2,F),np.uint64)
    def work(index):
        row,j=divmod(index,len(ps))
        a=low[j,0] if row==0 else high[j]
        assert not lib.flow_key(ps[j],item.ws[j],a,buf[j,row])
    parallel(work,len(ps)+t)
    return buf
