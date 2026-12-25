"""Standalone r129 trace; original exact residues at both interfaces."""
from integrated124 import *
from prod123 import code123,SHARED,U121,HERE,header,idx,arr,integer,build_cpp
from trace122 import tempfile
from pathlib import Path
here129=Path(__file__).resolve().parent
def text129():
    code=code123(4)
    start=code.index('    template<bool inv>\n    inline void fly122')
    end=code.index('    template<bool inv>\n    inline void cross',start)
    code=code[:start]+"""
    static inline U lazy(U x,const Factor& w){
        return x*w.w-U((Wide(x)*w.ratio)>>64)*w.p;
    }
    template<bool inv>
    inline void fly122(U &x,U &y,const Factor &w) const {
        U pp=2*p,a=x,b=y;
        if constexpr(inv){
            if(a>=pp)a-=pp;
            b=lazy(b,w);
            x=a+b;y=a+pp-b;
        }else{
            U v=a+b;
            x=v>=pp?v-pp:v;
            y=lazy(a+pp-b,w);
        }
    }
"""+code[end:]
    assert 'U q=flip?sub(0,c[t],p)' in code
    code=code.replace('U q=flip?sub(0,c[t],p):c[t];','U q=flip?(inv?4:2)*p-c[t]:c[t];').replace('c[t]=flip?sub(0,q,p):q;','c[t]=flip?(inv?4:2)*p-q:q;')
    # Last inverse block -> canonical before fold. Forward -> canonical before pointwise operations.
    for inv,sym in [('false','w'),('true','a')]:
        old='blocks<'+inv+',false>('+sym+');'
        assert code.count(old)==1
        code=code.replace(old,old+'\n        for(U &x:'+sym+'){if(x>=4*p)x-=4*p;if(x>=2*p)x-=2*p;if(x>=p)x-=p;}')
    return code
@lru_cache(None)
def trace129():
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'fast.cpp';path.write_text(text129())
        lib=build_cpp(path,flags=('-I',str(SHARED),'-I',str(U121),'-I',str(HERE),'-march=native'))
    lib.joint_layer.argtypes=header+[arr,integer,integer,arr,integer,integer,idx,integer,arr,arr,integer,idx,integer,word,arr,integer,integer]
    lib.packed_symmetric.argtypes=header+[arr,arr,integer]
    return lib
def attach129(op):
    op.plan.lib=op.ev.joint_lib=trace129()
