"""Linear projection at last inverse butterfly. Use only after timed comparison."""
from prod123 import *
@lru_cache(None)
def projection():
    code=code123(4)
    i=code.index('            line<true>(row);')
    j=code.index('            consume(i,j,row);',i)
    # DIT levels below n/2 use only the values from the same half.
    code=code[:i]+'''
            for(int h=1;h<m;h<<=1)for(int k=0;k<h;k++){
                auto w=cube.backward[k*(m/h)];
                for(int l=k;l<n;l+=2*h)fly122<true>(row[l],row[l+h],w);
            }
            // r_j = 3 B_j - A_j + A_{j-1} - B_{j-1}, with B already twiddled.
            U previous=0;
            for(int l=0;l<m;l++){
                U A=row[l],B=cube.backward[l](row[m+l]);
                U delta=sub(A,B,p);
                row[l]=scale(add(sub(add(B,B,p),delta,p),previous,p));
                previous=delta;
            }
            if(previous)throw 1;
'''+code[j:]
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'project.cpp';path.write_text(code)
        lib=build_cpp(path,flags=('-I',str(SHARED),'-I',str(U121),'-I',str(HERE)))
    lib.joint_layer.argtypes=libprod(4).joint_layer.argtypes
    lib.packed_symmetric.argtypes=libprod(4).packed_symmetric.argtypes
    return lib


