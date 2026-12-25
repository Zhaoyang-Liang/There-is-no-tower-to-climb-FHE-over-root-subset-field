#include <chrono>
#include "planned_subset64.cpp"

#include "cubes.hpp"
#include "symblocks.hpp"
// A stream of rows of the same evaluation key is shared by all output columns.
// digit layout [row,output,Schur index], state [output,lane,frequency].
extern "C" int cube_rows(int m,U p,U omega,const U *keys,const U *digits,
                           int rows,int outputs,U *state,double *timing,int mode) {
    using Clock=std::chrono::steady_clock;
    auto base=Clock::now();
    auto add_time=[&](int k){auto now=Clock::now(); timing[k]+=std::chrono::duration<double>(now-base).count();base=now;};
    int n=2*m;
    Index A(n),S(n+2);
    auto rev=reversal(n);
    std::vector<U> a(A.total),b(S.total),key(2*A.total);
    U inv=1;
    for(int k=0;k<6;k++) inv*=2-p*inv;
    Mult mont((W(1)<<64)%p,p);
    add_time(0);
    for(int row=0;row<rows;row++) {
        for(int lane=0;lane<2;lane++) {
            std::fill(b.begin(),b.end(),0);
            for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) for(int k=j+1;k<m;k++)
                b[sym(S,rev[k-2],rev[j-1],rev[i])]=mont(*keys++);
            add_time(1); if(mode==4)symlayer::transform(b,n,p,omega);else sym_transform(b,S,n,p,omega); add_time(2);
            int pos=lane*A.total;
            for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++)
                key[pos++]=b[S(i,j+1,k+2)];
            add_time(3);
        }
        for(int o=0;o<outputs;o++) {
            bool active=wedge::transform(a,digits,A,p,omega,mode);
            digits+=choose3(m);
            add_time(5);
            if(!active)continue;
            for(int lane=0;lane<2;lane++) {
                U *dest=state+size_t(2*o+lane)*A.total;
                const U *src=key.data()+lane*A.total;
                for(int j=0;j<A.total;j++) {
                    W z=W(a[j])*src[j];
                    U r=U((z+W(U(z)*(0-inv))*p)>>64);
                    dest[j]=add(dest[j],r>=p?r-p:r,p);
                }
            }
            add_time(6);
        }
    }
    return 0;
}


extern "C" int compare_transform(int m,U p,U omega,const U *digits,int mode,U *dst){
    Index A(2*m);auto rev=reversal(2*m);
    std::vector<U> a(A.total);
    if(mode){
        wedge::transform(a,digits,A,p,omega,mode);
    }else{
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){
            U v=*digits++;int sign,id=A.sorted(rev[i],rev[j],rev[k],sign);
            a[id]=sign>0?v:neg(v,p);
        }
        alt_transform(a,A,p,omega,false,true);
    }
    for(int i=0;i<A.total;i++)dst[i]=a[i]%p;
    return 0;
}
