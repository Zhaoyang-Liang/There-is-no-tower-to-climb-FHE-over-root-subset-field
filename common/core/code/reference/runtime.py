"""Local paths and native builds. No checkout outside this table directory is used."""
import os,sys,subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent
BACKEND=HERE/'backend'
for v in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS']:os.environ[v]='1'
sys.dont_write_bytecode=True
PATHS=['final','layout','products','core','switch','full/code','full/code/shared_pair/axis_round/adaptive','full/code/shared_pair/axis_round','full/code/shared_pair/fusion','full/code/shared_pair','base/scripts','base/src']
sys.path[:0]=[str(BACKEND/p) for p in PATHS]
os.environ['FHE_REFERENCE']=str(BACKEND/'base')
def build():
    native=BACKEND/'base/native';ext='.dylib' if sys.platform=='darwin' else '.so'
    flags=[]
    for p in [Path(os.environ.get('GMP_PREFIX','/opt/homebrew/opt/gmp')),Path(sys.prefix)]:
        if (p/'include/gmp.h').exists():
            flags=['-I'+str(p/'include'),'-L'+str(p/'lib'),'-Wl,-rpath,'+str(p/'lib')];break
    for var,lib,src in [('NTT_NATIVE64_LIB','full','planned_subset64'),('CRT_NATIVE_LIB','crt','crt_gmp'),('TOOM_NATIVE_LIB','toom','toom_gmp')]:
        binary=native/('lib'+lib+ext);source=native/(src+'.cpp')
        if not binary.exists():subprocess.run([os.getenv('CXX','c++'),'-std=c++17','-O3','-pthread','-shared','-fPIC',str(source),'-o',str(binary),*(flags+['-lgmp'] if lib!='full' else [])],check=True)
        os.environ[var]=str(binary)
if __name__=='__main__':
    build()
    import forward129,rational127,multiply,orbit122
    print('Native build and evaluator imports succeeded.')
