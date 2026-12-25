#include "planned_subset64.cpp"

// A stream of rows of the same evaluation key is shared by all output columns.
// digit layout [row,output,Schur index], state [output,lane,frequency].
extern "C" int switch_rows(int m,U p,U omega,const U *keys,const U *digits,
                           int rows,int outputs,U *state) {
    int n=2*m;
    Index A(n),S(n+2);
    auto rev=reversal(n);
    std::vector<U> a(A.total),b(S.total),key(2*A.total);
    U inv=1;
    for(int k=0;k<6;k++) inv*=2-p*inv;
    Mult mont((W(1)<<64)%p,p);
    for(int row=0;row<rows;row++) {
        for(int lane=0;lane<2;lane++) {
            std::fill(b.begin(),b.end(),0);
            for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) for(int k=j+1;k<m;k++)
                b[sym(S,rev[k-2],rev[j-1],rev[i])]=mont(*keys++);
            sym_transform(b,S,n,p,omega);
            int pos=lane*A.total;
            for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++)
                key[pos++]=b[S(i,j+1,k+2)];
        }
        for(int o=0;o<outputs;o++) {
            std::fill(a.begin(),a.end(),0);
            bool active=false;
            for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) for(int k=j+1;k<m;k++) {
                U v=*digits++;
                if(!v) continue;
                int sign,index=A.sorted(rev[i],rev[j],rev[k],sign);
                a[index]=sign>0?v:neg(v,p);
                active=true;
            }
            if(!active) continue;
            alt_transform(a,A,p,omega,false,true);
            for(int lane=0;lane<2;lane++) {
                U *dest=state+size_t(2*o+lane)*A.total;
                const U *src=key.data()+lane*A.total;
                for(int j=0;j<A.total;j++) {
                    W z=W(a[j])*src[j];
                    U r=U((z+W(U(z)*(0-inv))*p)>>64);
                    dest[j]=add(dest[j],r>=p?r-p:r,p);
                }
            }
        }
    }
    return 0;
}

extern "C" int switch_finish(int m,U p,U omega,const U *state,int outputs,U *out) {
    Index A(2*m);
    for(int o=0;o<2*outputs;o++) {
        std::vector<U> z(state,state+A.total);
        alt_transform(z,A,p,omega,true,false);
        if(reduce_alt(z,out,m,p)) return 1;
        state+=A.total;
        out+=choose3(m);
    }
    return 0;
}
