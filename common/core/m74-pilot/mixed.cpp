// Standalone k=3 multiply. Reuse the archived public triple indexing, modular
// scalar routines and exact final X^m -> X-2 reduction.
#include "packed_subset64.cpp"
#include <array>
using Vec=std::vector<U>;
constexpr int Max=256;
struct Step {
 int h,r,len;
 std::vector<Mult> lut;
 Step(int h0,int r0,U root,U p):h(h0),r(r0),len(h0*r0){
  for(int k=0;k<len;k++)
   for(int t=1;t<r;t++)lut.emplace_back(power(root,k*t,p),p);
 }
};
struct Plan {
 int n;
 U p;
 std::vector<int> perm;
 std::vector<Step> steps;
 Plan(int n,U w,U p):n(n),p(p),perm(n){
  std::vector<int> rad;
  for(int t=n;t>1;){
   int r=2;while(t%r)++r;
   rad.push_back(r);t/=r;
  }
  int h=1;
  for(int r:rad){
   steps.emplace_back(h,r,power(w,n/(h*r),p),p);h*=r;
  }
  for(int i=0;i<n;i++){
   int a=i,j=0;
   for(int r:rad){j=j*r+(a%r);a/=r;}
   perm[i]=j;
  }
 }
 void run(U*x,U*y)const{
  for(int i=0;i<n;i++)y[i]=x[perm[i]];
  U buf[Max];
  for(auto &st:steps){
   int h=st.h,r=st.r;
   for(int b=0;b<n;b+=st.len){
    if(r==2){
     for(int j=0;j<h;j++){
      U a=y[b+j],v=st.lut[j](y[b+h+j]);
      y[b+j]=add(a,v,p);y[b+j+h]=sub(a,v,p);
     }
    }else{
     for(int j=0;j<h;j++){
      for(int l=0;l<r;l++){
       U a=y[b+j];auto row=st.lut.data()+(l*h+j)*(r-1);
       for(int t=1;t<r;t++)a=add(a,row[t-1](y[b+j+t*h]),p);
       buf[l]=a;
      }
      for(int l=0;l<r;l++)y[b+j+l*h]=buf[l];
     }
    }
   }
  }
 }
};
// Apply one axis to the last two ordered coordinates. After two transforms
// use only strictly increasing frequency pairs. Repeated frequencies do
// not contribute to the product with the alternating tensor.
template<bool Alt>
static Vec cube(const U*src,int s,const Plan& T,int out){
 int n=T.n;U p=T.p;Index in(Alt?s:s+2),O(out);
 Vec temp(size_t(n)*s*s),mid(size_t(n)*(n-1)/2*s),res(O.total);
 U line[Max],freq[Max];
 for(int j=0;j<s;j++)for(int k=j+Alt;k<s;k++){
  for(int i=0;i<s;i++){
   if(Alt){
    if(i==j||i==k){line[i]=0;continue;}
    int sign,off=in.sorted(i,j,k,sign);
    line[i]=sign>0?src[off]:neg(src[off],p);
   }else line[i]=src[sym(in,i,j,k)];
  }
  std::fill(line+s,line+n,0);T.run(line,freq);
  for(int x=0;x<out;x++){
   temp[(x*s+k)*s+j]=freq[x];
   temp[(x*s+j)*s+k]=Alt?neg(freq[x],p):freq[x];
  }
 }
 for(int x=0;x<out-2;x++){
  int row=x*(2*out-x-1)/2;
  for(int k=0;k<s;k++){
   std::copy_n(temp.data()+(x*s+k)*s,s,line);
   std::fill(line+s,line+n,0);T.run(line,freq);
   for(int y=x+1;y<out-1;y++)mid[(row+y-x-1)*s+k]=freq[y];
  }
  for(int y=x+1;y<out-1;y++){
   std::copy_n(mid.data()+(row+y-x-1)*s,s,line);
   std::fill(line+s,line+n,0);T.run(line,freq);
   std::copy(freq+y+1,freq+out,res.data()+O(x,y,y+1));
  }
 }
 return res;
}
extern "C" int even_mul(const U*x,const U*y,U*out,int m,int n,U p,U w){
 if(m<4||m>128||n<2*m-3||n>Max||p>=(U(1)<<61)||p<5||(p-1)%n)return 1;
 if(power(w,n,p)!=1)return 2;
 for(int j=2;j<=n;j++)if(n%j==0&&power(w,n/j,p)==1)return 2;
 for(int i=0;i<choose3(m);i++)if(x[i]>=p||y[i]>=p)return 3;
 Plan fwd(n,w,p),rev(n,power(w,p-2,p),p);
 Vec a=cube<true>(x,m,fwd,n),b=cube<false>(y,m-2,fwd,n);
 for(size_t j=0;j<a.size();j++)a[j]=W(a[j])*b[j]%p;
 int lim=2*m-3;
 auto z=cube<true>(a.data(),n,rev,lim);
 Mult scale(power(U(n)*n*n%p,p-2,p),p);
 Vec v(choose3(2*m));Index F(2*m),G(lim);
 for(int i=0;i<lim;i++)for(int j=i+1;j<lim;j++)for(int k=j+1;k<lim;k++)v[F(i,j,k)]=scale(z[G(i,j,k)]);
 return reduce_alt(v,out,m,p);
}
extern "C" int even_roundtrip(int n,U p,U w){
 if(n<2||n>Max)return 1;
 Plan a(n,w,p),b(n,power(w,p-2,p),p);
 U x[Max],y[Max],z[Max];
 for(int i=0;i<n;i++)x[i]=(U(i+3)*103+61*i*i)%p;
 a.run(x,y);
 for(int i=0;i<n;i++){
  U ref=0;
  for(int j=0;j<n;j++)ref=add(ref,W(x[j])*power(w,i*j,p)%p,p);
  if(ref!=y[i])return 2;
 }
 b.run(y,z);
 for(int i=0;i<n;i++)if(z[i]!=W(x[i])*n%p)return 3;
 return 0;
}
