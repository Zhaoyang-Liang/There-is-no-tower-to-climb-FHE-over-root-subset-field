from init122 import *
import tempfile,ctypes
from lib import idx
from functools import lru_cache
from native import HERE as U121
SHARED=ROOT/'code/shared_pair'
TRI=(SHARED/'triangular.cpp').read_text()
BODY=(SHARED/'axis_round/adaptive/shared.cpp').read_text()

def source(mode):
    check(mode in (0,1,2,3,4),'kernel variant')
    base=(HERE/'triangle122.hpp').read_text()
    methods=TRI[TRI.index('    void transform_weight'):TRI.index('    void collect(Vec')]
    if mode in (3,4):
        base+=(HERE/'prune122.hpp').read_text()
        base=base.replace('for(int h=inv?1:m;', 'if(!inv)expand_first(f); for(int h=inv?1:m/2;')
        if mode==4:
            methods=methods[:methods.index('            line<true>(row);')]+'            final_fold(row,scale);\n'+methods[methods.index('            consume(i,j,row);'):]
    if mode==2:
        methods=methods.replace('for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) line<false>(&w[index(i,j)]);','').replace('line<true>(row);','')
    if mode:
        for inv in ('true','false'):
            methods=methods.replace('exterior<'+inv+'>','blocks<'+inv+','+('true' if mode==2 else 'false')+'>')
    return '#include "axis_round/stream.cpp"\n'+base+methods+'\n};\n'+BODY[BODY.index('extern "C" int spectra'):].replace('Stream a(m,p,omega);','Triangle122 a(m,p,omega);')

@lru_cache(None)
def lib122(mode):
    text=source(mode)
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'trace.cpp'
        path.write_text(text)
        lib=build_cpp(path,flags=('-I',str(SHARED),'-I',str(U121)))
    lib.joint_layer.argtypes=header+[arr,integer,integer,arr,integer,integer,idx,integer,arr,arr,integer,idx,integer,word,arr,integer,integer]
    return lib


