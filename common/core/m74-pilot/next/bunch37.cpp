// The public weights use length 150. The online contraction uses
// length 144 and one boundary convolution with no cyclic alias.
#define fc_drop_pair drop_base
#define fc_digits fc_digits150
#define fc_contract fc_contract150
// Exact finite-field arithmetic for paired two-variable convolutions.
// Length 150 = 2*3*5*5. A primitive 300th root supplies both the
// length-150 transform and a fourth root for splitting complex pairs.
#include "mixed.cpp"
#include <immintrin.h>
#include <cmath>
#include <cassert>
#include <algorithm>
namespace pc {
using V=__m512d;
using I=__m512i;
struct alignas(64) Cell{V v;};
using Grid=std::vector<Cell>;
constexpr int m=74,n=150,s=72,T=2628,pad=2632,bk=10,N=64824,F=n*(n-1)/2;
constexpr size_t plane=size_t(bk)*m*pad*6;
constexpr int pair(int i,int j){return i*(2*n-i-1)/2+j-i-1;}
constexpr int tri(int i,int j){return i*(2*s-i-1)/2+j;}
inline V rep(double x){return _mm512_set1_pd(x);}
inline V rnd(V x){return _mm512_roundscale_pd(x,_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);}

inline V quotient(V x,V inv){
    V shift=rep(0x1.8p+52);
    return _mm512_fmadd_pd(x,inv,shift)-shift;
}
inline I unpack(const U*x){
 I a=_mm512_cvtepu32_epi64(_mm256_loadu_si256((const __m256i*)x));
 I b=_mm512_cvtepu16_epi64(_mm_loadu_si128((const __m128i*)(x+4)));
 return a|_mm512_slli_epi64(b,32);
}
inline void pack(U*x,I a){
 _mm256_storeu_si256((__m256i*)x,_mm512_cvtepi64_epi32(a));
 _mm_storeu_si128((__m128i*)(x+4),_mm512_cvtepi64_epi16(_mm512_srli_epi64(a,32)));
}
inline bool valid(U p,U R){
 return (1ull<<47)<p && p<(1ull<<48) && power(R,150,p)==p-1 && power(R,100,p)!=1 && power(R,60,p)!=1 && _MM_GET_ROUNDING_MODE()==_MM_ROUND_NEAREST;
}
struct Field {
 U p,rot;
 V P,inv;
 Field(U p,U R):p(p),rot(power(R,75,p)),P(rep(p)),inv(rep(1./p)){}
 V center(V x)const{return _mm512_fnmadd_pd(quotient(x,inv),P,x);}
 V pos(V x)const{V y=center(x);return _mm512_mask_add_pd(y,_mm512_cmp_pd_mask(y,rep(0),_CMP_LT_OQ),y,P);}
 I canonical(V x)const{return _mm512_cvttpd_epu64(pos(x));}
 U val(double x)const{int64_t v=int64_t(x)%int64_t(p);return v<0?v+p:v;}
 V mul(V a,V b)const{
   V z=a*b,err=_mm512_fmsub_pd(a,b,z);
   V q=quotient(z,inv);
   return _mm512_fnmadd_pd(q,P,z)+err;
 }
};
struct Transform:Field {
 Plan plan;
 double tw[4][150*4]{};
 Transform(U p,U R,bool backward=false):Field(p,R),plan(n,power(R,backward?298:2,p),p){
   for(int j=1;j<4;j++){
     auto&t=plan.steps[j].lut;
     for(size_t k=0;k<t.size();k++)tw[j][k]=t[k].w;
   }
 }
 template<int H,int B,int J> inline void layer(V *y)const{
   for(int b=0;b<n;b+=H*B)for(int j=0;j<H;j++){
     V a[B],v[B];
     for(int t=0;t<B;t++)a[t]=y[b+j+t*H];
     #pragma GCC unroll 5
     for(int l=0;l<B;l++){
       V z=a[0];const double*row=&tw[J][(l*H+j)*(B-1)];
       #pragma GCC unroll 4
       for(int t=1;t<B;t++)z+=mul(a[t],rep(row[t-1]));
       v[l]=center(z);
     }
     for(int t=0;t<B;t++)y[b+j+t*H]=v[t];
   }
 }
 inline void line(const V*x,V*y)const{
   for(int i=0;i<n;i+=2){
     V a=x[plan.perm[i]],b=x[plan.perm[i+1]];
     y[i]=a+b;y[i+1]=a-b;
   }
   layer<2,3,1>(y);layer<6,5,2>(y);layer<30,5,3>(y);
 }
 // matrix indexed [x,b], independent vector lanes. Truncate only on output.
 void square(Cell*a,Cell*tmp,int srcx,int outb)const{
    alignas(64) V x[n]{},y[n];
    for(int i=0;i<srcx;i++){
       line(&a[i*n].v,y);
       for(int j=0;j<outb;j++)tmp[j*n+i].v=y[j];
    }
    for(int j=0;j<outb;j++){
       for(int i=0;i<srcx;i++)x[i]=tmp[j*n+i].v;
       line(x,y);
       for(int i=0;i<n;i++)a[i*n+j].v=y[i];
    }
 }
};
inline size_t addr(int block,int j,int t){return ((block*m+j)*pad+t)*6;}
struct Public {
 U p;
 Transform f,b;
 Index A;
 std::vector<int> ids;
 std::vector<double> mat;
 Public(U p,U R,const int64_t*M):p(p),f(p,R),b(p,R,true),A(m),ids(s*pad,0),mat(2*n*n){
    for(int x=0;x<s;x++)for(int i=0;i<s;i++)for(int j=i;j<s;j++)
       ids[x*pad+tri(i,j)]=sym(A,x,i,j);
    Mult scale(power(n*n,p-2,p),p);
    for(int c=0;c<2;c++){
       Vec a(n*n);U x[n],y[n];
       for(int i=0;i<m;i++){
           U*r=&a[i*n];
           for(int j=0;j<m;j++){
             int64_t t=M[(c*m+i)*m+j]%int64_t(p);r[j]=t<0?t+p:t;
           }
           for(int j=0;j<m-1;j++)r[m+j]=sub(r[j+1],add(r[j],r[j],p),p);
           f.plan.run(r,y);std::copy_n(y,n,r);
       }
       for(int j=0;j<n;j++){
          for(int i=0;i<n;i++)x[i]=a[i*n+j];
          f.plan.run(x,y);
          for(int i=0;i<n;i++)mat[(c*n+i)*n+j]=scale(y[i]);
       }
    }
 }
 void apply(const U*key,int c,int start,int stop,U*out)const{
    Grid a(n*n),z(n*n),tmp(n*n);
    for(int t=start;t<stop;t++){
       std::fill(a.begin(),a.begin()+m*n,Cell{rep(0)});
       for(int j=0;j<m-3;j++)for(int x=0;x<m;x++){
          I sum=_mm512_setzero_si512();
          for(int h=0;h<3;h++)if(x>=h&&x-h<s){
             auto id=_mm256_loadu_si256((const __m256i*)&ids[(x-h)*pad+t*8]);
             sum+=_mm512_i32gather_epi64(id,key+((h*(m-3)+j)*2+c)*N,8);
          }
          a[x*n+(j?n-j:0)].v=f.center(_mm512_cvtepu64_pd(sum));
       }
       f.square(a.data(),tmp.data(),m,n);
       for(int r=0;r<2;r++){
          for(int i=0;i<n*n;i++)z[i].v=f.mul(a[i].v,rep(mat[r*n*n+i]));
          b.square(z.data(),tmp.data(),n,m);
          U* base=out+(c*2+r)*plane;
          for(int bl=0;bl<bk;bl++)for(int j=0;j<m;j++){
             alignas(64) U buf[8][8]{};
             for(int l=0;l<8&&8*bl+l<m;l++){
                int i=8*bl+l;
                V v=z[i*n+j].v-rep(2)*z[(m+i)*n+j].v;
                if(i)v+=z[(m+i-1)*n+j].v;
                _mm512_store_si512(buf[l],f.canonical(v));
             }
             for(int k=0;k<8;k++){
                I v=_mm512_setr_epi64(buf[0][k],buf[1][k],buf[2][k],buf[3][k],buf[4][k],buf[5][k],buf[6][k],buf[7][k]);
                pack(base+addr(bl,j,t*8+k),v);
             }
          }
       }
    }
 }
};
extern "C" int fc_weights(int M,U p,U R,const int64_t*mat,const U*key,int c,int start,int stop,U*out){
 if(M!=m||!valid(p,R)||start<0||stop>pad/8||stop<=start||c<0||c>1)return 1;
 Public a(p,R,mat);a.apply(key,c,start,stop,out);return 0;
}
extern "C" int fc_diagonal(int M,U p,U R,const int64_t*diag,U factor,U*out){
 if(M!=m||!valid(p,R)||factor>=p)return 2;
 Field f(p,R);
 for(int r=0;r<2;r++)for(int bl=0;bl<bk;bl++)for(int j=0;j<m;j++){
   U*x=out+(2+r)*plane+addr(bl,j,0);
   alignas(64) double a[8]{};
   for(int l=0;l<8&&bl*8+l<m;l++)a[l]=diag[(r*m+bl*8+l)*m+j]%int64_t(p);
   pack(x,f.canonical(_mm512_cvtepu64_pd(unpack(x))+f.mul(_mm512_load_pd(a),rep(factor))));
 }
 return 0;
}
extern "C" int fc_drop_pair(int M,U p,U R,U u,int c,const U*rem,U*out){
 if(M!=m||!valid(p,R)||p==u||u>=2*p||c<0||c>1)return 3;
 Field f(p,R);
 V inv=rep(power(u%p,p-2,p)),K=rep(f.rot);
 for(size_t j=2*c*plane;j<(2*c+1)*plane;j+=6){
    auto div=[&](size_t i){
       V a=_mm512_cvtepu64_pd(unpack(rem+i));
       a=_mm512_mask_sub_pd(a,_mm512_cmp_pd_mask(a,rep(u/2),_CMP_GT_OQ),a,rep(u));
       return f.mul(_mm512_cvtepu64_pd(unpack(out+i))-a,inv);
    };
    V a=div(j),b=f.mul(div(j+plane),K);
    pack(out+j,f.canonical(a+b));pack(out+j+plane,f.canonical(a-b));
 }
 return 0;
}


extern "C" int fc_digits(int M,U p,U R,const U*src,int first,int stop,U*dst){
 if(M!=m||!valid(p,R))return 4;
 Transform f(p,R);Index idx(m);
 Grid a(n*n),tmp(n*n);
 double* out=(double*)dst;
 for(int bl=0;bl<bk;bl++){
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
       alignas(64) double x[8]{},y[8]{};
       for(int k=0;k<8&&8*bl+k<m;k++){
          int h=8*bl+k;if(h==i||h==j)continue;
          int sign,z=idx.sorted(h,i,j,sign);
          x[k]=sign*double(src[z]);y[k]=sign*double(src[z+N]);
       }
       V u=_mm512_load_pd(x),v=f.mul(_mm512_load_pd(y),rep(f.rot));
       a[i*n+j].v=f.center(u+v);a[j*n+i].v=f.center(u-v);
    }
    Grid g(n*n);
    for(int r=0;r<2;r++){
       std::fill(g.begin(),g.begin()+m*n,Cell{rep(0)});
       for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
          V v=a[(r?j:i)*n+(r?i:j)].v;
          g[i*n+j].v=v;g[j*n+i].v=rep(0)-v;
       }
       f.square(g.data(),tmp.data(),m,n);
       for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
          alignas(64) double q[8];_mm512_store_pd(q,g[i*n+j].v);
          for(int l=0;l<8&&8*bl+l<m;l++)out[(r*m+8*bl+l)*F+pair(i,j)]=q[l];
       }
    }
 }
 return 0;
}
extern "C" int fc_contract(int M,U p,U R,int k0,int k1,const U*weight,const U*digits,
                           int c,int bl,U*planes,size_t ws,size_t ds){
 if(M!=m||!valid(p,R)||bl<0||bl>=bk||k0<0||k1>10)return 5;
 Transform f(p,R),inv(p,R,true);
 Grid g(n*n),tmp(n*n),sum(F),save(m*m);
 V scale=rep(power(2*n*n,p-2,p)),ir=rep(power(f.rot,p-2,p));
 constexpr int high=2*m-3;
 for(int r=0;r<2;r++){
    std::fill(sum.begin(),sum.end(),Cell{rep(0)});
    for(int k=k0;k<k1;k++)for(int h=0;h<m;h++){
       const U* w=weight+k*ws+(2*c+r)*plane+addr(bl,h,0);
       const double* d=(const double*)(digits+k*ds)+(r*m+h)*F;
       // Clear high columns overwritten by the previous forward transform.
       for(int i=0;i<s;i++){
          for(int j=i;j<s;j++){
             V x=_mm512_cvtepu64_pd(unpack(w+6*tri(i,j)));
             g[i*n+j].v=g[j*n+i].v=x;
          }
          for(int j=s;j<n;j++)g[i*n+j].v=rep(0);
       }
       f.square(g.data(),tmp.data(),s,n);
       for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
           int l=pair(i,j);
           V z=sum[l].v+f.mul(g[i*n+j].v,rep(d[l]));
           sum[l].v=(h%8==7||h==m-1)?f.center(z):z;
       }
    }
    for(int i=0;i<n;i++){
       g[i*n+i].v=rep(0);
       for(int j=i+1;j<n;j++){
          V v=f.mul(sum[pair(i,j)].v,scale);
          g[i*n+j].v=v;g[j*n+i].v=rep(0)-v;
       }
    }
    inv.square(g.data(),tmp.data(),n,high);
    for(int i=0;i<m;i++)for(int j=0;j<high;j++){
       V a=g[i*n+j].v;
       if(i+m<high)a-=rep(2)*g[(m+i)*n+j].v;
       if(i&&m+i-1<high)a+=g[(m+i-1)*n+j].v;
       g[i*n+j].v=f.center(a);
    }
    for(int i=0;i<m;i++)for(int j=0;j<m;j++){
       V a=g[i*n+j].v;
       if(j+m<high)a-=rep(2)*g[i*n+m+j].v;
       if(j&&m+j-1<high)a+=g[i*n+m+j-1].v;
       if(!r)save[i*m+j].v=f.center(a);
       else{
          V b=save[i*m+j].v;
          size_t offset=((bl*m+i)*m+j)*8;
          constexpr size_t area=bk*m*m*8;
          _mm512_storeu_si512(planes+c*area+offset,f.canonical(b+a));
          _mm512_storeu_si512(planes+(2+c)*area+offset,f.canonical(f.mul(b-a,ir)));
       }
    }
 }
 return 0;
}
extern "C" int fc_join(int M,U p,const U* planes,U*out){
 if(M!=m)return 6;
 for(int r=0;r<4;r++){
   auto a=[&](int i,int j,int k){return planes[((i/8*m+j)*m+k)*8+i%8];};
   for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++)
     *out++=add(sub(a(i,j,k),a(j,i,k),p),a(k,i,j),p);
   planes+=bk*8*m*m;
 }
 return 0;
}
}


#undef fc_digits
#undef fc_drop_pair
#undef fc_contract
#include <array>
#include <mutex>
namespace bunch37 {
using pc::V;using pc::I;using pc::Cell;using pc::Grid;
using pc::unpack;using pc::addr;using pc::tri;using pc::plane;
using pc::rep;using pc::Field;using pc::rnd;
constexpr int n=144,m=74,s=72,L=n*(n-1)/2,H=L+n,wire=pc::F,N=pc::N;
constexpr int order(int x,int y){return x>y?order(y,x):x*(2*n-x-1)/2+y;}
constexpr int pair(int x,int y){return x*(2*n-x-1)/2+y-x-1;}
constexpr int freq(int i){return (81*(i%16)+64*(i/16))%144;}
constexpr int reverse2(int x){return 2*(x%2)+x/2;}
U get_root(U p,U R){
    if((p-1)%144||!pc::valid(p,R))return 0;
    for(unsigned g=2;g<100;g++){
        U z=power(g,(p-1)/144,p);
        if(power(z,72,p)==1||power(z,48,p)==1)continue;
        if(power(z,36,p)!=power(R,75,p))z=power(z,p-2,p);
        return power(z,36,p)==power(R,75,p)?z:0;
    }
    return 0;
}
struct Factor{
    double v,t;
    inline void init(U a,U p){v=a<=p/2?double(a):-double(p-a);t=v/double(p);}
    inline V operator()(V x,V p)const{
        V a=rep(v),q=pc::quotient(x,rep(t)),z=x*a,err=_mm512_fmsub_pd(x,a,z);
        return _mm512_fnmadd_pd(q,p,z)+err;
    }
};
struct Tri {
    uint16_t source[pc::T],inverse[pc::T];

    static int origin(int i){
        return (9*reverse2(i%4)+16*(3*((i/4)%3)+i/12))%144;
    }
    static int phase(int i){return 144-36*(origin(i)/36);}

    struct Early{uint16_t at[16],src[4];};
    template<int R> struct Block{uint16_t at[R*R];uint8_t pw[R*R];uint8_t a,b;};
    std::array<Early,666> a;
    std::array<Block<4>,666> b;
    std::array<Block<3>,1176> c,d;
    template<int R,class Blocks> void build(Blocks&blocks,int h){
        int k=0;
        for(int i=0;i<n/R;i++)for(int j=i;j<n/R;j++){
            auto&v=blocks[k++];v.a=i%h;v.b=j%h;
            for(int u=0;u<R;u++)for(int w=0;w<R;w++){
                v.at[R*u+w]=order(i/h*R*h+i%h+u*h,j/h*R*h+j%h+w*h);
                int r=R==4?reverse2(u):u,t=R==4?reverse2(w):w;
                if(R==4)v.pw[R*u+w]=(((r*9+phase(i/4*4+u))*v.a)+
                                      ((t*9+phase(j/4*4+w))*v.b))%n;
                else if(h==16)v.pw[R*u+w]=0;
                else v.pw[R*u+w]=((r*(v.a/16)+t*(v.b/16))*16)%n;
            }
        }
        assert(k==blocks.size());
    }

    struct Row { uint16_t off[16];uint8_t pow[16]; };
    struct Tile16 { uint16_t src[16][4];Row row[16]; };
    struct Tile9 { uint16_t src[9][9],dst[9][9]; };
    Tile16 wide[36];Tile9 narrow[120];
    Early da[90];
    Block<4> db[90];
    Block<3> dc[96],dd[96];

    uint16_t location[L];
    Block<3> final_all[1128],final_diag[48];
    Tri(){
        auto perm=[](int i){return origin(i)%36;};
        int k=0;
        for(int i=0;i<36;i++)for(int j=i;j<36;j++){
            auto&v=a[k++];
            for(int r=0;r<4;r++)for(int t=0;t<4;t++)v.at[r*4+t]=order(i*4+r,j*4+t);
            for(int r=0;r<2;r++)for(int t=0;t<2;t++){
                int x=perm(i)+36*r,y=perm(j)+36*t;
                
                v.src[2*r+t]=tri(std::min(x,y),std::max(x,y));
            }
        }
        assert(k==a.size());
        int size=0;
        std::fill_n(inverse,pc::T,65535);
        for(auto&q:a)for(auto&x:q.src){
            assert(x<pc::T);
            if(inverse[x]==65535){inverse[x]=size;source[size++]=x;}
            x=inverse[x];
        }
        assert(size==pc::T);
        build<4>(b,4);build<3>(c,16);build<3>(d,48);
        int ia=0,ib=0;
        auto pos=[](int n,int i,int j){return n*i-i*(i+1)/2+j;};
        for(int w=0;w<9;w++)for(int z=w;z<9;z++){
            for(int i=0;i<4;i++)for(int j=0;j<4;j++){
                if(w==z&&i>j)continue;
                int h=pos(36,4*w+i,4*z+j);
                if(w==z){da[ib]=a[h];db[ib]=b[h];ib++;continue;}
                auto&e=wide[ia];
                int f=4*i+j;
                for(int k=0;k<4;k++)e.src[f][k]=a[h].src[k];
                for(int k=0;k<16;k++){
                    e.row[f].off[k]=b[h].at[k];e.row[f].pow[k]=b[h].pw[k];
                }
            }
            ia+=w!=z;
        }
        assert(ia==36&&ib==90);
        int ic=0,id=0,ie=0;
        for(int w=0;w<16;w++)for(int z=w;z<16;z++){
            for(int i=0;i<3;i++)for(int j=0;j<3;j++){
                if(w==z&&i>j)continue;
                int x=w+16*i,y=z+16*j;
                int h=pos(48,std::min(x,y),std::max(x,y));
                if(w==z){dc[id]=c[h];dd[id]=d[h];id++;continue;}
                auto&e=narrow[ic];
                int f=3*i+j;
                for(int r=0;r<3;r++)for(int t=0;t<3;t++){
                    e.src[f][3*r+t]=order(48*i+w+16*r,48*j+z+16*t);
                    e.dst[f][3*r+t]=order(16*i+w+48*r,16*j+z+48*t);
                }
            }
            ic+=w!=z;
        }
        assert(ic==120&&id==96);
        int a0=0,a1=0;std::fill_n(location,L,65535);
        for(int i=0,k=0;i<48;i++)for(int j=i;j<48;j++,k++){
            if(i==j)final_diag[a1++]=d[k];
            else final_all[a0++]=d[k];
            for(int r=0;r<3;r++)for(int t=0;t<3;t++){
                int x=i+48*r,y=j+48*t;
                if(x>=y&&i==j)continue;
                int h=pair(std::min(x,y),std::max(x,y));
                assert(location[h]==65535);
                location[h]=i==j?9*1128+3*(a1-1)+(r==0?t-1:2):9*(a0-1)+3*r+t;
                assert(d[k].at[r*3+t]==order(x,y));
            }
        }
        assert(a0==1128&&a1==48);
        std::array<int,L> mark{};
        for(auto x:location){assert(x<L);assert(!mark[x]++);}
    }
};
const Tri& layout(){static const Tri t;return t;}
struct FFT:Field{
    const Tri &blocks;
    Plan plan;
    Factor tw[n];
    FFT(U p,U R,U w):Field(p,R),blocks(layout()),plan(n,w,p){
        for(int i=0;i<n;i++)tw[i].init(power(w,i,p),p);
    }
    inline V times_i(V x)const{return tw[36](x,P);}
    template<int h,int r> inline void step(V*y)const{
        for(int b=0;b<n;b+=h*r)for(int j=0;j<h;j++){
            V *t=y+b+j,a=t[0],u=tw[j*n/(h*r)](t[h],P);
            if constexpr(r==2){
                t[0]=a+u;t[h]=a-u;
            }else{
                V v=tw[2*j*n/(h*r)](t[2*h],P),d=tw[48](u-v,P);
                t[0]=a+u+v;t[h]=a-v+d;t[2*h]=a-u-d;
            }
        }
    }
    inline void line(const V*x,V*y)const{
        for(int i=0;i<n;i+=2){
            V a=x[plan.perm[i]],b=x[plan.perm[i+1]];
            y[i]=a+b;y[i+1]=a-b;
        }
        step<2,2>(y);step<4,2>(y);step<8,2>(y);step<16,3>(y);step<48,3>(y);
        for(int i=0;i<n;i++)y[i]=center(y[i]);
    }
    void square(Cell*a,Cell*buf,int lim)const{
        alignas(64) V x[n]{},v[n];
        for(int i=0;i<lim;i++){
            line(&a[i*n].v,v);for(int j=0;j<n;j++)buf[j*n+i].v=v[j];
        }
        for(int j=0;j<n;j++){
            for(int i=0;i<lim;i++)x[i]=buf[j*n+i].v;
            line(x,v);for(int i=0;i<n;i++)a[i*n+j].v=v[i];
        }
    }
    struct Quad {V a,b,c,d;};
    static inline Quad had(V a,V b,V c,V d){
        V x=a+b,y=a-b,z=c+d,w=c-d;
        return {x+z,y+w,x-z,y-w};
    }
    static inline void put(Cell*a,const uint16_t*index,int k,Quad z){
        a[index[k]].v=z.a;a[index[k+2]].v=z.b;
        a[index[k+8]].v=z.c;a[index[k+10]].v=z.d;
    }
    inline void early(const U*w,Cell*a,const Tri::Early&q)const{
        auto get=[&](int j){return _mm512_cvtepu64_pd(unpack(w+6*q.src[j]));};
        V A=get(0),B=get(1),C=get(2),D=get(3),b=times_i(B),c=times_i(C),d=times_i(D);
        put(a,q.at,0,had(A,B,C,D));put(a,q.at,1,had(A,b,C,d));
        put(a,q.at,4,had(A,B,c,d));put(a,q.at,5,had(A,b,c,-D));
    }
    inline void four(Cell*a,const Tri::Block<4>&q)const{
        auto get=[&](int j){V x=a[q.at[j]].v;return tw[q.pw[j]](x,P);};
        auto first=[&](int k){return had(get(k),get(k+1),get(k+4),get(k+5));};
        Quad A=first(0),B=first(2),C=first(8),D=first(10);
        put(a,q.at,0,had(A.a,B.a,C.a,D.a));
        put(a,q.at,1,had(A.b,times_i(B.b),C.b,times_i(D.b)));
        put(a,q.at,4,had(A.c,B.c,times_i(C.c),times_i(D.c)));
        put(a,q.at,5,had(A.d,times_i(B.d),times_i(C.d),-D.d));
    }
    template<bool simple> inline void three(Cell*a,const Tri::Block<3>&q)const{
        auto get=[&](int j){V x=a[q.at[j]].v;return j&&!simple?tw[q.pw[j]](x,P):center(x);};
        V A=get(0),B=get(1),C=get(2),D=get(3),E=get(4),G=get(5),J=get(6),K=get(7),L=get(8);
        auto emit=[&](V x,V y,V z,int u,int v){
            V d=tw[48](y-z,P);
            a[q.at[u]].v=x-z+d;a[q.at[v]].v=x-y-d;
        };
        a[q.at[0]].v=(A+B+C)+(D+E+G)+(J+K+L);
        emit(A+D+J,B+E+K,C+G+L,1,2);
        emit(A+B+C,D+E+G,J+K+L,3,6);
        emit(A+G+K,B+D+L,C+E+J,4,8);
        emit(A+E+L,C+D+K,B+G+J,5,7);
    }

    inline void row16(const U*w,Cell*a,const uint16_t*idx)const{
        auto get=[&](int j){return _mm512_cvtepu64_pd(unpack(w+6*idx[j]));};
        V A=get(0),B=get(1),C=get(2),D=get(3),b=times_i(B),c=times_i(C),d=times_i(D);
        auto emit=[&](int k,Quad q){
            a[16*k].v=q.a;a[16*(k+2)].v=q.b;a[16*(k+8)].v=q.c;a[16*(k+10)].v=q.d;
        };
        emit(0,had(A,B,C,D));emit(1,had(A,b,C,d));
        emit(4,had(A,B,c,d));emit(5,had(A,b,c,-D));
    }
    inline void col16(Cell*a,const Tri::Row&q,const Cell*x)const{
        auto get=[&](int j){return tw[q.pow[j]](x[j].v,P);};
        auto first=[&](int k){return had(get(k),get(k+1),get(k+4),get(k+5));};
        Quad A=first(0),B=first(2),C=first(8),D=first(10);
        put(a,q.off,0,had(A.a,B.a,C.a,D.a));
        put(a,q.off,1,had(A.b,times_i(B.b),C.b,times_i(D.b)));
        put(a,q.off,4,had(A.c,B.c,times_i(C.c),times_i(D.c)));
        put(a,q.off,5,had(A.d,times_i(B.d),times_i(C.d),-D.d));
    }
    inline void first16(const U*w,Cell*g)const{
        alignas(64) Cell temp[256];
        for(auto&q:blocks.wide){
            for(int a=0;a<16;a++)row16(w,temp+a,q.src[a]);
            for(int a=0;a<16;a++)col16(g,q.row[a],temp+a*16);
        }
        for(auto&q:blocks.da)early(w,g,q);
        for(auto&q:blocks.db)four(g,q);
    }
    template<class Get,class Store> inline void base3(Get get,Store save)const{
        V A=get(0),B=get(1),C=get(2),D=get(3),E=get(4),G=get(5),J=get(6),K=get(7),L=get(8);
        auto emit=[&](V x,V y,V z,int u,int v){
            V d=tw[48](y-z,P);
            save(u,x-z+d);save(v,x-y-d);
        };
        save(0,(A+B+C)+(D+E+G)+(J+K+L));
        emit(A+D+J,B+E+K,C+G+L,1,2);
        emit(A+B+C,D+E+G,J+K+L,3,6);
        emit(A+G+K,B+D+L,C+E+J,4,8);
        emit(A+E+L,C+D+K,B+G+J,5,7);
    }
    inline void second9(Cell*g)const{
        alignas(64) Cell temp[81];
        for(auto&q:blocks.narrow){
            for(int i=0;i<9;i++)base3([&](int j){return center(g[q.src[i][j]].v);},
                                         [&](int j,V x){temp[9*j+i].v=x;});
            for(int i=0;i<9;i++)base3([&](int j){
                V x=temp[9*i+j].v;return j?tw[16*((i/3)*(j/3)+(i%3)*(j%3))](x,P):center(x);},
                                         [&](int j,V x){g[q.dst[i][j]].v=x;});
        }
        for(auto&q:blocks.dc)three<true>(g,q);
        for(auto&q:blocks.dd)three<false>(g,q);
    }

    template<class Emit> inline void accumulate(const U*w,Cell*g,Emit emit)const{
        first16(w,g);
        for(auto&q:blocks.c)three<true>(g,q);
        int off=0;
        for(auto&q:blocks.final_all){
            base3([&](int j){V x=g[q.at[j]].v;return j?tw[q.pw[j]](x,P):center(x);},
                  [&](int j,V x){emit(off+j,x);});
            off+=9;
        }
        for(auto&q:blocks.final_diag){
            three<false>(g,q);
            emit(off,g[q.at[1]].v);emit(off+1,g[q.at[2]].v);emit(off+2,g[q.at[5]].v);
            off+=3;
        }
    }
    void spectrum(const U*w,Cell*g)const{
        first16(w,g);
        for(auto&q:blocks.c)three<true>(g,q);
        for(auto&q:blocks.d)three<false>(g,q);
    }
};

using pc::bk;
extern "C" int fc_permute(U*data,size_t blocks){
    const Tri& t=layout();
    alignas(64) U buf[6*pc::T];
    for(size_t i=0;i<blocks;i++){
        for(int j=0;j<pc::T;j++)__builtin_memcpy(buf+6*j,data+6*t.source[j],6*sizeof(U));
        __builtin_memcpy(data,buf,sizeof(buf));
        data+=6*pc::pad;
    }
    return 0;
}
extern "C" int check_symmetric(U p,U R,const U*w){
 U root=get_root(p,R);if(!root)return -1;
 FFT f(p,R,root);Grid g(n*n),tmp(n*n),a(H);
 std::vector<U> packed(w,w+pc::pad*6);fc_permute(packed.data(),1);f.spectrum(packed.data(),a.data());
 for(int i=0;i<s;i++)for(int j=i;j<s;j++)
    g[i*n+j].v=g[j*n+i].v=_mm512_cvtepu64_pd(unpack(w+6*tri(i,j)));
 f.square(g.data(),tmp.data(),s);
 for(int i=0;i<n;i++)for(int j=i;j<n;j++){
    I x=f.canonical(a[order(i,j)].v),y=f.canonical(g[freq(i)*n+freq(j)].v);
    if(_mm512_cmpneq_epi64_mask(x,y))return 1+order(i,j);
 }
 return 0;
}
extern "C" int fc_digits(int M,U p,U R,const U*src,int first,int stop,U*dst){
 U root=get_root(p,R);if(M!=m||!root)return 4;
 FFT f(p,R,root);Index idx(m);
 Grid a(n*n),tmp(n*n),g(n*n);
 double* out=(double*)dst;
 for(int bl=0;bl<bk;bl++){
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
       alignas(64) double x[8]{},y[8]{};
       for(int k=0;k<8&&8*bl+k<m;k++){
          int h=8*bl+k;if(h==i||h==j)continue;
          int sign,z=idx.sorted(h,i,j,sign);
          x[k]=sign*double(src[z]);y[k]=sign*double(src[z+N]);
       }
       V u=_mm512_load_pd(x),v=f.mul(_mm512_load_pd(y),rep(f.rot));
       a[i*n+j].v=f.center(u+v);a[j*n+i].v=f.center(u-v);
    }
    for(int r=0;r<(stop==m?1:2);r++){
       std::fill(g.begin(),g.begin()+m*n,Cell{rep(0)});
       for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
          V v=a[(r?j:i)*n+(r?i:j)].v;
          g[i*n+j].v=v;g[j*n+i].v=-v;
       }
       auto save=[&](int j,V v){
           alignas(64) double q[8];_mm512_store_pd(q,v);
           for(int l=0;l<8&&8*bl+l<m;l++)out[(r*m+8*bl+l)*wire+j]=q[l];
       };
       alignas(64) V edge[n];
       f.line(&g[(m-1)*n].v,edge);
       for(int j=0;j<n;j++)save(L+j,edge[j]);
       f.square(g.data(),tmp.data(),m);
       for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)save(f.blocks.location[pair(i,j)],g[freq(i)*n+freq(j)].v);
    }
 }
 return 0;
}

extern "C" int fc_tail_pack(U*weight){
    constexpr size_t start=9*m*pc::pad*6;
    for(size_t i=0;i<m*pc::T;i++){
        U *x=weight+start+(i/pc::T*pc::pad+i%pc::T)*6;
        // Each 48-bit entry is stored as one 32-bit low piece and
        // one 16-bit high piece. The unused six entries receive three
        // new pairs in order (component, root) = (1,+),(0,-),(1,-).
        uint32_t u=0,v=0,w=0;
        __builtin_memcpy(&u,x+plane+4,4);
        __builtin_memcpy(&v,x+2*plane+4,4);
        __builtin_memcpy(&w,x+3*plane+4,4);
        x[1]=x[2*plane];x[2]=x[plane];x[3]=x[3*plane];
        x[4]=uint32_t(x[4])|(U(v)<<32);x[5]=u|(U(w)<<32);
    }
    return 0;
}
static int fc_tail(int M,U p,U R,int k0,int k1,const U*weight,const U*digits,
                           int c,int bl,U*planes,size_t ws,size_t ds){
 U root=get_root(p,R);if(M!=m||!root||bl<0||bl>=bk||k0<0||k1>10)return 5;
 FFT f(p,R,root),back(p,R,power(root,p-2,p));
 Grid g(n*n),tmp(n*n),sum(H),save(m*m);
 V scale=rep(power(2*n*n,p-2,p)),edge_scale=rep(power(2*n,p-2,p)),ir=rep(power(f.rot,p-2,p));
 alignas(64) V wx[n]{},wy[n],u[m];
 if(c==1)return 0;
 constexpr int r=0;
 {
    std::fill(sum.begin(),sum.end(),Cell{rep(0)});
    for(int k=k0;k<k1;k++)for(int h=0;h<m;h++){
       const U* w=weight+k*ws+(2*c+r)*plane+addr(bl,h,0);
       const int mode=ds>>60;
       const bool common=mode!=0&&k==(mode==3?2:0);
       const int ix=mode==3?(k==2?0:k+1):k;
       const size_t pitch=ds&((1ull<<60)-1);
       const double* d=(const double*)(digits+ix*pitch)+((common?0:r)*m+h)*wire;

       for(int j=0;j<s;j++)wx[j]=_mm512_cvtepu64_pd(unpack(w+6*f.blocks.inverse[tri(j,s-1)]));
       f.line(wx,wy);
       auto add=[&](int l,V x){
           V y=_mm512_mask_blend_pd(0xf0,rep(d[l]),rep(d[l+(common?0:m*wire)]));
           V z=sum[l].v+f.mul(x,y);
           sum[l].v=(h%16==15||h==m-1)?f.center(z):z;
       };
       f.accumulate(w,g.data(),add);
       for(int j=0;j<n;j++)add(L+j,wy[j]);
    }
    for(int i=0;i<n;i++){
       g[i*n+i].v=rep(0);wx[i]=f.mul(sum[L+i].v,edge_scale);
       for(int j=i+1;j<n;j++){
          V v=f.mul(sum[f.blocks.location[pair(i,j)]].v,scale);
          g[freq(i)*n+freq(j)].v=v;g[freq(j)*n+freq(i)].v=-v;
       }
    }
    back.line(wx,wy);std::fill(wx,wx+n,rep(0));
    back.square(g.data(),tmp.data(),n);
    auto fold=[&](int i,auto read){
       V a=read(i);
       if(i+m<n)a-=rep(2)*read(m+i);
       if(i&&m+i-1<n)a+=read(m+i-1);
       return f.center(a);
    };
    for(int i=0;i<m;i++){
       u[i]=fold(i,[&](int l){return wy[l];});
       for(int j=0;j<n;j++)g[i*n+j].v=fold(i,[&](int l){return g[l*n+j].v;});
    }
    // y^144-1 = y^71 - 2*y^70 - 1 modulo y^74-y+2.
    auto alpha=[&](int i){return rep(i==0?-1:(i==70?-2:(i==71?1:0)));};
    for(int i=0;i<m;i++)for(int j=0;j<m;j++){
       V a=fold(j,[&](int l){return g[i*n+l].v;})+alpha(i)*u[j]-alpha(j)*u[i];
       V x=f.center(a);
       V y=_mm512_shuffle_f64x2(x,x,0x4e);
       I z=f.canonical(x+y),w=f.canonical(f.mul(x-y,ir));
       size_t offset=((bl*m+i)*m+j)*8;
       constexpr size_t area=bk*m*m*8;
       auto store=[&](U*dst,I x){
           _mm_storeu_si128((__m128i*)dst,_mm512_castsi512_si128(x));
           _mm_storeu_si128((__m128i*)(dst+area),_mm512_extracti32x4_epi32(x,1));
       };
       store(planes+offset,z);store(planes+offset+2*area,w);
    }
 }
 return 0;
}
extern "C" int fc_contract(int M,U p,U R,int k0,int k1,const U*weight,const U*digits,
                           int c,int bl,U*planes,size_t ws,size_t ds){
 if(bl==9)return fc_tail(M,p,R,k0,k1,weight,digits,c,bl,planes,ws,ds);
 U root=get_root(p,R);if(M!=m||!root||bl<0||bl>=bk||k0<0||k1>10)return 5;
 FFT f(p,R,root),back(p,R,power(root,p-2,p));
 Grid g(n*n),tmp(n*n),sum(H),save(m*m);
 V scale=rep(power(2*n*n,p-2,p)),edge_scale=rep(power(2*n,p-2,p)),ir=rep(power(f.rot,p-2,p));
 alignas(64) V wx[n]{},wy[n],u[m];
 for(int r=0;r<2;r++){
    std::fill(sum.begin(),sum.end(),Cell{rep(0)});
    for(int k=k0;k<k1;k++)for(int h=0;h<m;h++){
       const U* w=weight+k*ws+(2*c+r)*plane+addr(bl,h,0);
       const int mode=ds>>60;
       const bool common=mode!=0&&k==(mode==3?2:0);
       const int ix=mode==3?(k==2?0:k+1):k;
       const size_t pitch=ds&((1ull<<60)-1);
       const double* d=(const double*)(digits+ix*pitch)+((common?0:r)*m+h)*wire;

       for(int j=0;j<s;j++)wx[j]=_mm512_cvtepu64_pd(unpack(w+6*f.blocks.inverse[tri(j,s-1)]));
       f.line(wx,wy);
       auto add=[&](int l,V x){
           V z=sum[l].v+f.mul(x,rep(d[l]));
           sum[l].v=(h%16==15||h==m-1)?f.center(z):z;
       };
       f.accumulate(w,g.data(),add);
       for(int j=0;j<n;j++)add(L+j,wy[j]);
    }
    for(int i=0;i<n;i++){
       g[i*n+i].v=rep(0);wx[i]=f.mul(sum[L+i].v,edge_scale);
       for(int j=i+1;j<n;j++){
          V v=f.mul(sum[f.blocks.location[pair(i,j)]].v,scale);
          g[freq(i)*n+freq(j)].v=v;g[freq(j)*n+freq(i)].v=-v;
       }
    }
    back.line(wx,wy);std::fill(wx,wx+n,rep(0));
    back.square(g.data(),tmp.data(),n);
    auto fold=[&](int i,auto read){
       V a=read(i);
       if(i+m<n)a-=rep(2)*read(m+i);
       if(i&&m+i-1<n)a+=read(m+i-1);
       return f.center(a);
    };
    for(int i=0;i<m;i++){
       u[i]=fold(i,[&](int l){return wy[l];});
       for(int j=0;j<n;j++)g[i*n+j].v=fold(i,[&](int l){return g[l*n+j].v;});
    }
    // y^144-1 = y^71 - 2*y^70 - 1 modulo y^74-y+2.
    auto alpha=[&](int i){return rep(i==0?-1:(i==70?-2:(i==71?1:0)));};
    for(int i=0;i<m;i++)for(int j=0;j<m;j++){
       V a=fold(j,[&](int l){return g[i*n+l].v;})+alpha(i)*u[j]-alpha(j)*u[i];
       if(!r)save[i*m+j].v=f.center(a);
       else{
          V b=save[i*m+j].v;
          size_t offset=((bl*m+i)*m+j)*8;
          constexpr size_t area=bk*m*m*8;
          _mm512_storeu_si512(planes+c*area+offset,f.canonical(b+a));
          _mm512_storeu_si512(planes+(2+c)*area+offset,f.canonical(f.mul(b-a,ir)));
       }
    }
 }
 return 0;
}
} // namespace bunch37


extern "C" int fc_embed(U p,U ratio,U*dst,size_t count){
    if(!ratio||ratio>=p||count%6)return 1;
    pc::Field f(p,1);pc::V k=pc::rep(ratio);
    for(size_t i=0;i<count;i+=6){
        pc::V x=_mm512_cvtepu64_pd(pc::unpack(dst+i));
        pc::pack(dst+i,f.canonical(f.mul(x,k)));
    }
    return 0;
}


extern "C" int fc_drop_pair(int M,U p,U R,U u,int c,const U*rem,U*out){
    int rc=pc::drop_base(M,p,R,u,c,rem,out);if(rc)return rc;
    return bunch37::fc_permute(out+2*c*pc::plane,2*pc::bk*pc::m);
}

extern "C" int fc_same(uint64_t p,uint64_t scale,const uint64_t*old,const uint64_t*newer){
    constexpr int N=64824;
    uint64_t err=0;
    for(int i=0;i<N;i++){
        err|=uint64_t(__uint128_t(old[i])*scale%p)^newer[i];
        err|=old[N+i]|newer[N+i];
    }
    return err!=0;
}
