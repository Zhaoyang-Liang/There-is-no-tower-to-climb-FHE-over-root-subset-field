#include <cstdint>
#include <vector>
#include <cstddef>
using U=uint64_t;
using W=__uint128_t;
static U power(U a,U n,U p){U z=1;for(;n;n>>=1,a=W(a)*a%p)if(n&1)z=W(z)*a%p;return z;}
static inline U mul(U a,U w,U quotient,U p){U h=(W(a)*quotient)>>64;U r=a*w-h*p;return r>=p?r-p:r;}
static void transform(std::vector<U>& data,int side,U p,U omega,bool inverse){
    if(inverse)omega=power(omega,p-2,p);
    std::vector<int> rev(side);std::vector<U>w(side),quotient(side),line(side);
    for(int i=1;i<side;++i)rev[i]=(rev[i>>1]>>1)|((i&1)*(side>>1));
    for(int width=2;width<=side;width*=2){U step=power(omega,side/width,p),v=1;
        for(int j=0;j<width/2;++j){w[width/2+j]=v;quotient[width/2+j]=(W(v)<<64)/p;v=W(v)*step%p;}}
    size_t volume=data.size();
    for(size_t stride=1;stride<volume;stride*=side)
      for(size_t base=0;base<volume;base+=stride*side)for(size_t off=0;off<stride;++off){
        U*ptr=data.data()+base+off;
        for(int j=0;j<side;++j)line[j]=ptr[size_t(rev[j])*stride];
        for(int width=2;width<=side;width*=2){int half=width/2;
          for(int b=0;b<side;b+=width)for(int j=0;j<half;++j){
            U u=line[b+j],v=mul(line[b+j+half],w[half+j],quotient[half+j],p),s=u+v;
            line[b+j]=s>=p?s-p:s;line[b+j+half]=u>=v?u-v:u+p-v;}}
        for(int j=0;j<side;++j)ptr[size_t(j)*stride]=line[j];
      }
    if(inverse){U f=power(volume%p,p-2,p),t=(W(f)<<64)/p;for(U&v:data)v=mul(v,f,t,p);}
}
static inline U fold(U low,U high,U previous,U p){U z=low+2*p-2*high+previous;while(z>=p)z-=p;return z;}
extern "C" int subset_mul64(const U*x,const U*mono,U*out,int m,U p,U omega){
    if(m<4 || (m&(m-1)) || p>=(U(1)<<61) || p<5)return 1;
    int side=2*m;if(power(omega,side,p)!=1 || power(omega,m,p)==1)return 2;
    size_t volume=size_t(side)*side*side;
    std::vector<U>a(volume),b(volume);
    const int perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    const int signs[6]={1,-1,-1,1,1,-1};
    size_t n=0;
    for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)for(int k=j+1;k<m;++k,++n){
      if(x[n]>=p || mono[n]>=p)return 3;
      int s[3]={i,j,k},t[3]={k-2,j-1,i};
      for(int l=0;l<6;++l){const int*r=perms[l];
        a[(size_t(s[r[0]])*side+s[r[1]])*side+s[r[2]]]=signs[l]>0||!x[n]?x[n]:p-x[n];
        b[(size_t(t[r[0]])*side+t[r[1]])*side+t[r[2]]]=mono[n];}}
    transform(a,side,p,omega,false);transform(b,side,p,omega,false);
    for(size_t i=0;i<volume;++i)a[i]=W(a[i])*b[i]%p;
    std::vector<U>().swap(b);transform(a,side,p,omega,true);
    for(int i=0;i<side;++i)for(int j=0;j<side;++j){
      U*line=a.data()+(size_t(i)*side+j)*side;
      if(line[side-1])return 4;
      for(int k=0;k<m;++k)line[k]=fold(line[k],line[k+m],k?line[k+m-1]:0,p);}
    for(int i=0;i<side;++i)for(int k=0;k<m;++k){
      U*line=a.data()+size_t(i)*side*side+k;
      if(line[size_t(side-1)*side])return 5;
      for(int j=0;j<m;++j)line[size_t(j)*side]=fold(line[size_t(j)*side],line[size_t(j+m)*side],j?line[size_t(j+m-1)*side]:0,p);}
    for(int j=0;j<m;++j)for(int k=0;k<m;++k){
      U*line=a.data()+size_t(j)*side+k;size_t stride=size_t(side)*side;
      if(line[size_t(side-1)*stride])return 6;
      for(int i=0;i<m;++i)line[size_t(i)*stride]=fold(line[size_t(i)*stride],line[size_t(i+m)*stride],i?line[size_t(i+m-1)*stride]:0,p);}
    n=0;for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)for(int k=j+1;k<m;++k)
      out[n++]=a[(size_t(i)*side+j)*side+k];
    return 0;
}
