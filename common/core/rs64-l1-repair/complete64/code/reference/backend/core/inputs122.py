from trace122 import *
import threading

@lru_cache(None)
def input_lib(mode):
    text=source(mode)
    dh=(SHARED/'fusion/direct.hpp').read_text()
    dh=dh[dh.index('namespace {'):].replace('Direct','ViewDirect').replace('const std::vector<Vec> &prepared','const std::vector<const U*> &prepared')
    text=text[:text.index('        std::vector<Vec> x;')]+'''        std::vector<const U*> x;
        for(int i=0;i<2*ni;i++)x.push_back(reinterpret_cast<const U*>(c[i]));
'''+text[text.index('        if(nm && !merge)'):]
    text=text.replace('Direct(a,omega)','ViewDirect(a,omega)').replace('Direct D(a,omega)','ViewDirect D(a,omega)')
    text=text.replace('struct Triangle122:', '#include "inputs122.hpp"\n'+dh+'\nstruct Triangle122:')
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'views.cpp'
        path.write_text(text)
        lib=build_cpp(path,flags=('-I',str(SHARED),'-I',str(U121),'-I',str(HERE)))
    lib.joint_layer.argtypes=header+[arr,integer,integer,arr,integer,integer,idx,integer,arr,arr,integer,idx,integer,word,arr,integer,integer]
    lib.packed_symmetric.argtypes=header+[arr,arr,integer]
    return lib

class Inputs:
    """No cached ciphertext crosses a layer. A hit uses the same input object, level and prime."""
    def __init__(self,ev,mode=1,limit=None):
        self.ev=ev;self.lib=input_lib(mode)
        self.limit=min(ev.budget//9,4<<30) if limit is None else limit
        self.lock=threading.Lock()
        self.active=False
    def begin(self,inputs):
        check(not self.active and not hasattr(self.ev,'inputs122'),'nested layer')
        self.active=True
        self.bank={};self.used=0;self.stats=Counter()
        self.ev.inputs122=self
        self.refs=inputs
    def end(self):
        self.bank.clear()
        del self.ev.inputs122,self.refs
        self.active=False
        return dict(self.stats,peak_bytes=self.used)
    def prepare(self,components,ps):
        # Keep NumPy objects reachable throughout the C++ call, including unbanked views.
        from kernels import residues
        m=self.ev.A.m
        hold=[]
        ptr=np.empty((len(ps),2*len(components)),dtype=np.uint64)
        check(ctypes.sizeof(ctypes.c_void_p)==8,'pointer width')
        todo=[]
        for h,c in enumerate(x for pair in components for x in pair):
            missing=[]
            for j,p in enumerate(ps):
                w=self.ev.A.schur.kernels[j].omega
                key=(id(c),p,w)
                if key in self.bank:
                    owner,row=self.bank[key]
                    check(owner is c,'input identity')
                    self.stats['hit']+=1
                    ptr[j,h]=row.ctypes.data
                else:missing.append((j,key))
            if missing:
                rr=residues([c],[ps[j] for j,_ in missing])
                for a,(j,key) in enumerate(missing):
                    row=np.empty(comb(2*m,2)*2*m,np.uint64)
                    hold.append(row)
                    ptr[j,h]=row.ctypes.data
                    todo.append((key,rr[a],row))
                    if self.used+row.nbytes<=self.limit:
                        self.bank[key]=(c,row);self.used+=row.nbytes
        self.stats['miss']+=len(todo)
        def one(t):
            (_,p,w),src,row=todo[t]
            check(not self.lib.packed_symmetric(m,p,w,src,row,0),'input spectrum')
        self.ev.parallel(one,len(todo))
        return ptr,hold

def attach(joint,mode=1,limit=None):
    joint.plan=Inputs(joint.ev,mode,limit)
    joint.ev.joint_lib=joint.plan.lib


