"""Share the original small real digit on the first three edges.
A public scalar is folded into each bypass table at setup. Residues of
the two scaled input digits are checked before the shared spectrum is read."""
import ctypes as c,os,numpy as np
from pathlib import Path
def shifts(comp):
    a,b=comp.engine.flat['skip_shifts'][1:]
    E=int(comp.ev.cfg['linear_weight_scales']['forward'][0])
    return 1<<a,E<<b
def init(comp):
    assert hasattr(comp,'entry') and not hasattr(comp,'cached')
    assert comp.depth==2 and comp.lift3 and comp.include_skip
    assert tuple(comp.entry.ps)==tuple(comp.ps[:comp.short])
    assert tuple(comp.entry.roots)==tuple(comp.roots[:comp.short])
    lib=comp.lib
    lib.fc_same.argtypes=[c.c_uint64,c.c_uint64,c.c_void_p,c.c_void_p]
    comp.reuse_scale=shifts(comp)
    comp.shared=np.empty((3,len(comp.ps),2,74,11175),np.uint64)
    comp.phase=0
    comp.projection.meta.update(digit_buffer_bytes=comp.shared.nbytes,bypass_scalars=list(comp.reuse_scale))
def activate(comp,raw,stage,stat):
    c=comp.engine.composed
    assert 0<=stage<3 and c.phase==stage
    c.phase=(stage+1)%3
    if stage==0:
        assert comp is c.entry and raw.shape[1:]==(1,2,64824)
        c.small=raw[:,0].copy()
        assert not np.any(c.small[:,1])
        stat.update(single_channel_digit=len(c.small))
    else:
        assert comp is c and len(c.small)==comp.short
        k=0 if stage==1 else 2
        f=c.reuse_scale[stage-1]
        def verify(h):
            p=c.ps[h]
            assert not c.lib.fc_same(p,f%p,c.small[h].ctypes.data,raw[h,k].ctypes.data)
        c.ev.parallel(verify,c.short)
        stat.update(shared_digits=c.short,checked_residues=c.short*2*64824)
        if stage==2:del c.small
    return c.shared
def edit_driver(s,edit):
    s=edit(s,'        D=np.empty((d,nt,2,m,F),np.uint64)',"""        mode=(stage+1 if stage<3 and hasattr(engine.composed,'shared') else 0)
        if mode:
            from share_digits import activate
            D=activate(self,raw,stage,stat)
        else:D=np.empty((d,nt,2,m,F),np.uint64)""")
    s=edit(s,'            rc=lib.fc_digits(m,ps[h],roots[h],raw[h,k],0,2*m,D[k,h])',"""            if mode==2 and k==0 or mode==3 and k==2:return
            out=k+int(mode==3)
            rc=lib.fc_digits(m,ps[h],roots[h],raw[h,k],0,m if mode==1 else 2*m,D[out,h])""")
    s=edit(s,'D.strides[0]//8)', '(D.strides[0]//8)+(mode<<60))')
    return s
def generate():
    p=Path('next')
    s=(p/'w37.cpp').read_text()
    j=s.rindex('extern "C" int fc_digits(')
    top,s=s[:j],s[j:]
    s=s.replace('    for(int r=0;r<2;r++){','    for(int r=0;r<(stop==m?1:2);r++){',1)
    old='       const double* d=(const double*)(digits+k*ds)+(r*m+h)*wire;'
    assert s.count(old)==2
    s=s.replace(old,'''       const int mode=ds>>60;
       const bool common=mode!=0&&k==(mode==3?2:0);
       const int ix=mode==3?(k==2?0:k+1):k;
       const size_t pitch=ds&((1ull<<60)-1);
       const double* d=(const double*)(digits+ix*pitch)+((common?0:r)*m+h)*wire;''')
    assert s.count('d[l+m*wire]')==1
    s=s.replace('d[l+m*wire]','d[l+(common?0:m*wire)]')
    s+=r'''
extern "C" int fc_same(uint64_t p,uint64_t scale,const uint64_t*old,const uint64_t*newer){
    constexpr int N=64824;
    uint64_t err=0;
    for(int i=0;i<N;i++){
        err|=uint64_t(__uint128_t(old[i])*scale%p)^newer[i];
        err|=old[N+i]|newer[N+i];
    }
    return err!=0;
}
'''
    (p/'same37.cpp').write_text((top+s).replace('w37','same37'))
if __name__=='__main__':generate()
