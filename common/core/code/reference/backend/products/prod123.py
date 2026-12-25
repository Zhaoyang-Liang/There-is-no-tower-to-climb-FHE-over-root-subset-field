"""R122 integration. Detect complete signed pairs on actual integer edge IDs,
fall back for all unmatched blocks. No assumptions on numbering of sparse lanes."""
from kernel123 import *
from inputs122 import Inputs
from axes122 import Joint
def code123(how):
    s=source(1)
    dh=(SHARED/'fusion/direct.hpp').read_text()
    dh=dh[dh.index('namespace {'):].replace('Direct','ViewDirect').replace('const std::vector<Vec> &prepared','const std::vector<const U*> &prepared')
    s=s[:s.index('        std::vector<Vec> x;')]+'''        std::vector<const U*> x;
        for(int i=0;i<2*ni;i++)x.push_back(reinterpret_cast<const U*>(c[i]));
'''+s[s.index('        if(nm && !merge)'):]
    s=s.replace('Direct(a,omega)','ViewDirect(a,omega)').replace('Direct D(a,omega)','ViewDirect D(a,omega)')
    s=s.replace('struct Triangle122:', '#include "inputs122.hpp"\n'+dh+'\nstruct Triangle122:')
    if how in [2,3]:
        # Instead of two long spectral multiplications, apply iota and 1/2 to
        # the short coefficient arrays, before zero extension. No extra spectrum.
        loc=s.index('    template<class Consumer>')
        new='''
    void pair_weight(Vec &a,Vec &b,int t,const U* va,const U* vb,const Factor& half,const Factor& imag)const{
        std::fill(a.begin(),a.end(),0);std::fill(b.begin(),b.end(),0);
        for(auto e:slices[t]){
            size_t dst=index(std::min(e.x,e.y),std::max(e.x,e.y));
            for(int j=0;j<L;j++){
                size_t src=(e.z*L+j)*N+e.id;
                U x=half(va[src]),y=imag(vb[src]);
                U r=add(x,y,p),s=sub(x,y,p);
                a[dst+j]=e.x<e.y?add(a[dst+j],r,p):sub(a[dst+j],r,p);
                b[dst+j]=e.x<e.y?add(b[dst+j],s,p):sub(b[dst+j],s,p);
            }
        }
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
            line<false>(&a[index(i,j)]);line<false>(&b[index(i,j)]);
        }
        blocks<false,false>(a);blocks<false,false>(b);
    }
'''
        s=s[:loc]+new+s[loc:]
    if how>=3:
        # Compute the linear row functional once for all three u orders.
        # Last two recovered slices use the original Moments::add_row.
        w=(SHARED/'fusion/window.cpp').read_text()
        f=w[w.index('    void add_row('):w.index('    // Direct giant jump')]
        f=f.replace('void add_row','void inject123')
        f=f[:f.index('                    U z=mul')]+'''                    U z=tmp[j];
'''+f[f.index('                    if(twice)'):]
        f=f.replace('        for(int a=0;a<orders;a++) {','''        U tmp[64];
        tmp[0]=add(t1(row[m-1]),t2(row[0]),p);
        for(int j=1;j<width;j++)tmp[j]=sub(t1(row[m-1-j]),t3(row[m-j]),p);
        for(int a=0;a<orders;a++) {''')
        f='''struct Moments123: Moments{
    using Moments::Moments;
    Factor t1=Factor(m-1,p),t2=Factor(m,p),t3=Factor(2*m,p);
'''+f+'};\n'
        s=s.replace('struct Triangle122:',f+'struct Triangle122:').replace('std::vector<Moments>','std::vector<Moments123>').replace('z[j].add_row','z[j].inject123')
    start=s.index('        Vec w(a.size);',s.index('extern "C" int joint_layer'))
    end=s.index('            int last=-1;',start)
    glue=(here/'group123.inc').read_text().replace('MODE123',str(1 if how==4 else how))
    s=s[:start]+glue+s[end:]
    if how in [1,4]:s=s[:s.index('            a.pair_weight')]+s[s.index('            // pair weight done'):]
    s=s.replace('                auto e=edges+4*j;','                if(taken[j])continue;\n                auto e=edges+4*j;')
    return s
@lru_cache(None)
def libprod(how):
    check(how in [1,2,3,4],'algorithm')
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'new.cpp';path.write_text(code123(how))
        lib=build_cpp(path,flags=('-I',str(SHARED),'-I',str(U121),'-I',str(HERE)))
    lib.joint_layer.argtypes=header+[arr,integer,integer,arr,integer,integer,idx,integer,arr,arr,integer,idx,integer,word,arr,integer,integer]
    lib.packed_symmetric.argtypes=header+[arr,arr,integer]
    return lib
def attach123(joint,how=3):
    joint.plan=Inputs(joint.ev)
    joint.plan.lib=joint.ev.joint_lib=libprod(how)
