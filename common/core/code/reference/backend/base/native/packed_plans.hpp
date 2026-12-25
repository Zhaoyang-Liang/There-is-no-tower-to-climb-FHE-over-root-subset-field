#include <array>
#include <atomic>
#include <mutex>

// Public index plans are shared by all CRT-prime threads. No key material or
// ciphertext coefficients enter these tables.
struct ButterflyPlan{
  std::vector<std::array<int,2>> positive,negative,symmetric;
  std::vector<int> double_alt;
  std::vector<std::array<int,3>> double_sym;
  std::array<int,4> triple;
};
struct TransformPlan{
  int n;std::vector<int>lookup;std::vector<ButterflyPlan>butterflies;
  TransformPlan(int dim):n(dim),lookup(dim*dim,-1){
    Index A(n),S(n+2);
    for(int h=1;h<n;h*=2)for(int b=0;b<n;b+=2*h)for(int v=0;v<h;++v){
      int i=b+v,j=i+h;lookup[i*n+j]=butterflies.size();butterflies.emplace_back();auto&P=butterflies.back();
      for(int r=0;r<n;++r)if(r!=i&&r!=j){
        for(int s=r+1;s<n;++s)if(s!=i&&s!=j){
          int si,sj,ai=A.sorted(i,r,s,si),aj=A.sorted(j,r,s,sj);
          (si==sj?P.positive:P.negative).push_back({{ai,aj}});
        }
        int sign;P.double_alt.push_back(A.sorted(i,j,r,sign));
        for(int s=r;s<n;++s)if(s!=i&&s!=j)P.symmetric.push_back({{sym(S,i,r,s),sym(S,j,r,s)}});
        P.double_sym.push_back({{sym(S,i,i,r),sym(S,i,j,r),sym(S,j,j,r)}});
      }
      P.triple={{sym(S,i,i,i),sym(S,i,i,j),sym(S,i,j,j),sym(S,j,j,j)}};
    }
  }
};
static const ButterflyPlan& butterfly_plan(int n,int i,int j){
  static std::atomic<TransformPlan*>cache[129]{};static std::mutex mutex;
  TransformPlan*P=cache[n].load(std::memory_order_acquire);
  if(!P){std::lock_guard<std::mutex>guard(mutex);P=cache[n].load(std::memory_order_relaxed);
    if(!P){P=new TransformPlan(n);cache[n].store(P,std::memory_order_release);}}
  return P->butterflies[P->lookup[i*n+j]];
}
static void alt_butterfly(std::vector<U>&a,const Index&I,int i,int j,U w,U p){
  const auto&P=butterfly_plan(I.n,i,j);Mult M(w,p);
  for(const auto&v:P.positive){U x=a[v[0]],y=M(a[v[1]]);a[v[0]]=add(x,y,p);a[v[1]]=sub(x,y,p);}
  for(const auto&v:P.negative){U x=a[v[0]],y=M(a[v[1]]);a[v[0]]=sub(x,y,p);a[v[1]]=neg(add(x,y,p),p);}
  for(int index:P.double_alt){U x=M(a[index]);a[index]=neg(add(x,x,p),p);}
}
static void sym_butterfly(std::vector<U>&a,const Index&I,int n,int i,int j,U w,U p){
  const auto&P=butterfly_plan(n,i,j);Mult M(w,p),M2(W(w)*w%p,p),M3(W(W(w)*w%p)*w%p,p);
  for(const auto&v:P.symmetric){U x=a[v[0]],y=M(a[v[1]]);a[v[0]]=add(x,y,p);a[v[1]]=sub(x,y,p);}
  for(const auto&v:P.double_sym){
    U x=a[v[0]],y=M(a[v[1]]),z=M2(a[v[2]]),twice=add(y,y,p),sum=add(x,z,p);
    a[v[0]]=add(sum,twice,p);a[v[1]]=sub(x,z,p);a[v[2]]=sub(sum,twice,p);
  }
  const auto&v=P.triple;U x=a[v[0]],y=M(a[v[1]]),z=M2(a[v[2]]),t=M3(a[v[3]]);
  U y3=add(add(y,y,p),y,p),z3=add(add(z,z,p),z,p);
  a[v[0]]=add(add(x,y3,p),add(z3,t,p),p);a[v[1]]=sub(add(x,y,p),add(z,t,p),p);
  a[v[2]]=add(sub(sub(x,y,p),z,p),t,p);a[v[3]]=sub(add(sub(x,y3,p),z3,p),t,p);
}
