// Direct terms D(M+Z)c0 and D(Z)c1 for two main inputs. Off-diagonal
// contributions of c1 have already been included in the composed table.
// This never constructs a tensor with one axis for each switch direction.
#include "planned_subset64.cpp"
#include <vector>
namespace direct {
using I=__int128_t;
inline U residue(I v,U p){v%=p;return v<0?U(v+p):U(v);}
struct Table {
    int m,ni;
    U p;
    std::vector<U> matrix;
    Table(int m,int ni,U p,const int64_t* data):m(m),ni(ni),p(p),matrix(2*ni*m*m){
        for(int a=0;a<ni;a++)for(int i=0;i<m;i++)for(int j=0;j<m;j++){
            int at=i*m+j;
            const int64_t* x=data+a*2*m*m;
            int d=(i*ni+a)*m+j;
            matrix[d]=residue(I(x[at])+x[at+m*m],p);
            matrix[d+ni*m*m]=residue(x[at+m*m],p);
        }
    }
    void apply(const U* src,U* z,int first,int stop){
        Index ind(m);
        int N=ind.total;const int stride=ni*m;
        alignas(64) U a[256],b[256];
        for(int u=0;u<m;u++)for(int v=u+1;v<m;v++){
            int pos=u*(2*m-u-1)/2+v-u-1;
            if(pos<first||pos>=stop)continue;
            for(int l=0;l<m;l++)for(int h=0;h<ni;h++){
                U x=0,y=0;
                if(l!=u&&l!=v){
                    int sign,k=ind.sorted(l,u,v,sign);
                    x=src[(2*h)*N+k];y=src[(2*h+1)*N+k];
                    if(sign<0){x=neg(x,p);y=neg(y,p);}
                }
                a[h*m+l]=x;b[h*m+l]=y;
            }
            for(int i=0;i<m;i++)if(i!=u&&i!=v){
                W x=0,y=0;
                const U* l=matrix.data()+i*stride;
                const U* r=l+m*stride;
                for(int j=0;j<stride;j++){x+=W(a[j])*l[j];y+=W(b[j])*r[j];}
                z[(pos*m+i)*2]=x%p;z[(pos*m+i)*2+1]=y%p;
            }
        }
    }
};
}
extern "C" int rs_apply_direct(int m,int ni,U p,const int64_t* mat,const U* x,U* rows,int first,int stop){
    if(m<8||m>64||ni<1||ni>4||p>=(U(1)<<60)||first<0||stop<=first||stop>m*(m-1)/2)return 1;
    direct::Table table(m,ni,p,mat);
    table.apply(x,rows,first,stop);return 0;
}
extern "C" int rs_join_direct(int m,U p,const U* v,U* y){
    int N=choose3(m),k=0;
    auto get=[&](int i,int j,int h,int s){
        int pos=j*(2*m-j-1)/2+h-j-1;
        return v[(pos*m+i)*2+s];
    };
    for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int c=b+1;c<m;c++,k++){
        for(int s=0;s<2;s++)y[s*N+k]=add(sub(get(a,b,c,s),get(b,a,c,s),p),get(c,a,b,s),p);
    }
    return 0;
}

// Only component zero is needed when component one is in the prepared table.
extern "C" int rs_first_direct(int m,int ni,U p,const int64_t* mat,const U* src,U* out,int first,int stop){
    if(m<8||m>64||ni<1||ni>4||p>=(U(1)<<60)||first<0||stop<=first||stop>m*(m-1)/2)return 1;
    direct::Table table(m,ni,p,mat);
    Index ind(m);
    int N=ind.total,stride=m*ni;
    alignas(64) U a[256];
    for(int u=0;u<m;u++)for(int v=u+1;v<m;v++){
        int pos=u*(2*m-u-1)/2+v-u-1;
        if(pos<first||pos>=stop)continue;
        for(int l=0;l<m;l++){
            if(l==u||l==v){
                for(int h=0;h<ni;h++)a[h*m+l]=0;
                continue;
            }
            int sign,k=ind.sorted(l,u,v,sign);
            for(int h=0;h<ni;h++){
                U x=src[h*N+k];
                a[h*m+l]=sign<0?neg(x,p):x;
            }
        }
        for(int i=0;i<m;i++)if(i!=u&&i!=v){
            W x=0;
            const U* r=table.matrix.data()+i*stride;
            for(int j=0;j<stride;j++)x+=W(a[j])*r[j];
            out[pos*m+i]=x%p;
        }
    }
    return 0;
}
extern "C" int rs_accumulate_first(int m,U p,U factor,const U* v,U* y){
    if(m<8||m>64||factor>=p)return 1;
    Mult mul(factor,p);
    auto get=[&](int i,int j,int h){
        int pos=j*(2*m-j-1)/2+h-j-1;
        return v[pos*m+i];
    };
    int k=0;
    for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int c=b+1;c<m;c++,k++){
        U w=add(sub(get(a,b,c),get(b,a,c),p),get(c,a,b),p);
        y[k]=add(y[k],mul(w),p);
    }
    return 0;
}
