from kernel_adapter import *
@lru_cache(None)
def bridge(tri=True,drop=0,compact=False,wide=False):
    from bridge import compile_bridge
    ref=compile_bridge()
    if not tri and not drop and not compact and not wide:return ref
    s=(runtime.BACKEND/'full/code/shared_pair/fusion/bridge.cpp').read_text().replace('m>64','m>74')
    if tri:
        s=(kernels/'triangular.hpp').read_text().replace('#pragma once','')+'\n'+s
        s=change(s,'    Basis basis(m);','''    static const Basis basis(m);
    static const bool ok=triangular::valid(basis.sparse);
    if(!ok || m!=basis.m)return 14;''')
        s=change(s,'values(np*N),buf(m*m*m),mono','values(np*N),mono')
        s=change(s,'basis.monomial(src,&values[i*N],buf,p[i])','triangular::solve(basis.sparse,src,&values[i*N],p[i])')
    if drop:
        assert 0<drop<63
        mark='            for(int k=0;k<digits;k++) {'
        s=change(s,mark, f"""            if(mpz_cmp(cap,Mh)>0)return 16;
            mpz_add_ui(x,x,1ULL<<{drop-1});
            mpz_fdiv_q_2exp(x,x,{drop});
"""+mark)
    flags=('-I',str(kernels))
    if wide:
        s=change(s,'return convert_digits(false,m,','return convert_digits(true,m,')
    if compact:
        if not tri:raise ValueError('compact bridge requires triangular solve')
        s='#include <algorithm>\n'+(kernels/'digits.hpp').read_text().replace('#pragma once','')+'\n'+s
        s=change(s,'Vec values(np*N),mono(size_t(nq)*digits*N);','Vec values(np*N); std::vector<digit_carry::Word> mono(size_t(digits)*N);')
        a=s.index('                for(int t=0;t<nq;t++) mono[')
        b=s.index('    }\n    return 0;',a)
        s=s[:a]+"""                if(!mono[k*N+j].read(digit))return 33;
            }
            if(mpz_sgn(x))return 7;
        }
        for(int k=0;k<digits;k++){
            U* target=out+((size_t(r)*digits+k)*outputs+o)*N;
            int rc=digit_carry::emit(&mono[k*N],basis.sparse,N,q,nq,target,size_t(directions)*digits*outputs*N);
            if(rc)return rc;
        }
"""+s[b:]
        flags+=('-mavx512f','-mavx512dq','-mprefer-vector-width=512')
    with TemporaryDirectory() as d:
        f=Path(d)/'bridge_tri.cpp';f.write_text(s)
        lib=build_cpp(f,gmp=True,flags=flags)
    lib.to_digits_block.argtypes=ref.to_digits_block.argtypes
    return lib

