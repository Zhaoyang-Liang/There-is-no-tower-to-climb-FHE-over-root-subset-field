#pragma once
// Bit-reversed exterior NTT with the inverse root, followed by a gather
// implementation of wedge^3(X^m -> X-2). Requires cubes.hpp and symblocks.hpp.
namespace exterior_inverse {
using Wide=__uint128_t;
struct Item { int src, weight; };
struct Plan {
    std::vector<wedge::Slot> scatter;
    std::vector<int> zero;
    std::vector<int> offsets;
    std::vector<Item> items;
    explicit Plan(int n) {
        const int m=n/2;
        Index A(n);
        auto rev=reversal(n);
        scatter.reserve(A.total);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
            scatter.push_back(wedge::Slot::get(A,rev[i],rev[j],rev[k]));
            if(k>2*m-4)zero.push_back(A(i,j,k));
        }
        // For output index i use coefficient i, -2 times m+i, and m+i-1.
        auto options=[=](int i) {
            std::vector<std::pair<int,int>> h{{i,1}};
            if(i+m<=2*m-4)h.emplace_back(i+m,-2);
            if(i>0 && i+m-1<=2*m-4)h.emplace_back(i+m-1,1);
            return h;
        };
        offsets.push_back(0);
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){
            for(auto [x,a]:options(i))for(auto [y,b]:options(j))for(auto [z,c]:options(k)){
                if(x==y||x==z||y==z)continue;
                int sign,pos=A.sorted(x,y,z,sign);
                items.push_back({pos,sign*a*b*c});
            }
            offsets.push_back(items.size());
        }
    }
};
inline const Plan& get(int n){
    static std::mutex mut;
    static std::unique_ptr<Plan> store[129];
    std::lock_guard<std::mutex> guard(mut);
    if(!store[n])store[n].reset(new Plan(n));
    return *store[n];
}
inline int apply(std::vector<U>& a,const Index& A,U p,U omega,U *out){
    if(p>=(U(1)<<60)||A.n>128||A.n<8||int(a.size())!=A.total)return 9;
    int n=A.n,m=n/2;
    auto& plan=get(n);
    std::vector<U> temp(A.total);
    for(int j=0;j<A.total;j++)plan.scatter[j].write(temp.data(),a[j],p);
    const auto& pl=wedge::plan(n);
    U root=power(omega,p-2,p);
    for(auto&s:pl.stages)wedge::stage(temp.data(),s,m,p,root);
    for(auto j:plan.zero)if(symlayer::canonical(temp[j],p))return 4;
    // Each magnified row has l1 norm <= 4^3. Bias covers any negative
    // sum of lazy input representatives up to 4p, without signed overflow.
    Mult norm(power(U(n)*n*n%p,p-2,p),p);
    for(int k=0;k+1<int(plan.offsets.size());k++){
        __int128 sum=__int128(256)*p;
        for(int r=plan.offsets[k];r<plan.offsets[k+1];r++){
            auto z=plan.items[r];
            sum+=__int128(temp[z.src])*z.weight;
        }
        out[k]=norm(Wide(sum)%p);
    }
    return 0;
}
}
