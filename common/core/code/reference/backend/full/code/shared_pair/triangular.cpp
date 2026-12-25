// Keep the original kernel as the exact comparison implementation.
#include "edge.cpp"
namespace {
struct Triangle : Ring {
    int n;
    size_t size;
    Triangle(int m,U p,U omega):Ring(m,p,omega),n(2*m),size(size_t(n)*(n-1)/2*n) {}
    size_t index(int i,int j) const { return size_t(i*(2*n-i-1)/2+j-i-1)*n; }
    // Apply the exterior square of each FFT butterfly to rows indexed by i<j.
    template<bool inverse>
    void exterior(Vec& a) const {
        const auto& roots=inverse?cube.backward:cube.forward;
        for (int h=inverse?1:n/2;h>=1 && h<n;h=inverse?2*h:h/2)
            for (int block=0;block<n;block+=2*h) for (int offset=0;offset<h;offset++) {
                int i=block+offset,j=i+h;
                auto w=roots[offset*(n/(2*h))];
                for (int r=0;r<n;r++) {
                    if (r==i || r==j) continue;
                    U* left=&a[index(std::min(i,r),std::max(i,r))];
                    U* right=&a[index(std::min(j,r),std::max(j,r))];
                    bool flip=(i<r && r<j);
                    for (int t=0;t<n;t++) {
                        U x=left[t],y=right[t];
                        if (inverse) y=w(y);
                        left[t]=flip?sub(x,y,p):add(x,y,p);
                        U diff=flip?sub(0,add(x,y,p),p):sub(x,y,p);
                        right[t]=inverse?diff:w(diff);
                    }
                }
                U* diagonal=&a[index(i,j)];
                for(int t=0;t<n;t++) {
                    U z=w(diagonal[t]);
                    diagonal[t]=sub(0,add(z,z,p),p);
                }
            }
    }
    template<bool inverse>
    void line(U *v) const {
        const auto& roots=inverse?cube.backward:cube.forward;
        for (int h=inverse?1:n/2;h>=1 && h<n;h=inverse?2*h:h/2)
            for (int j=0;j<h;j++) {
                auto w=roots[j*(n/(2*h))];
                for (int i=j;i<n;i+=2*h) {
                    U x=v[i],y=v[i+h];
                    if (inverse) y=w(y);
                    v[i]=add(x,y,p);
                    U diff=sub(x,y,p);
                    v[i+h]=inverse?diff:w(diff);
                }
            }
    }
    Vec packed_input(const U *c) const {
        Vec dense=input(c),packed(size);
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++)
            std::copy_n(&dense[(i*n+j)*n],n,&packed[index(i,j)]);
        return packed;
    }
    void transform_weight(Vec &w,int u,const U *coeff) const {
        std::fill(w.begin(),w.end(),0);
        for (auto e:slices[u]) {
            U *row=&w[index(std::min(e.x,e.y),std::max(e.x,e.y))];
            for (int b=0;b<L;b++) {
                U z=coeff[(e.z*L+b)*N+e.id];
                row[b]=e.x<e.y?add(row[b],z,p):sub(row[b],z,p);
            }
        }
        for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) line<false>(&w[index(i,j)]);
        exterior<false>(w);
    }
    template<class Consumer>
    void collect_rows(Vec &a, Consumer consume) const {
        exterior<true>(a);
        // Apply the exterior square of the fold X^m = X-2 before v inversion.
        // Low pairs are already in place. Each high pair contributes to <=4 pairs.
        for(int i=0;i<n-1;i++) for(int j=std::max(i+1,m);j<n-1;j++) {
            const U *src=&a[index(i,j)];
            for(int l=0;l<=(i>=m);l++) for(int r=0;r<=1;r++) {
                int x=i<m?i:i-m+l,y=j-m+r;
                if(x==y) continue;
                U* dest=&a[index(std::min(x,y),std::max(x,y))];
                int factor=(i<m || l?1:-2)*(r?1:-2)*(x<y?1:-1);
                for(int v=0;v<n;v++) {
                    U z=src[v];
                    if(factor==4 || factor==-4) z=add(z,z,p);
                    if(factor!=1 && factor!=-1) z=add(z,z,p);
                    dest[v]=factor>0?add(dest[v],z,p):sub(dest[v],z,p);
                }
            }
        }
        Factor scale(power(cube.size,p-2,p),p);
        for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) {
            U *row=&a[index(i,j)];
            line<true>(row);
            for(int v=0;v<m-1;v++) {
                U z=row[v+m];
                row[v]=sub(row[v],add(z,z,p),p);
                row[v+1]=add(row[v+1],z,p);
            }
            for(int v=0;v<m;v++) row[v]=scale(row[v]);
            consume(i,j,row);
        }
    }
    void collect(Vec &a,Vec &product,int u) const {
        collect_rows(a,[&](int i,int j,const U *row) {
            for(int v=0;v<m;v++) {
                scatter(product,at(i,j,0)*m+v,m,u,row[v]);
                scatter(product,at(j,i,0)*m+v,m,u,sub(0,row[v],p));
            }
        });
    }
    void evaluate(const U* weights,const U* inputs,int count,U* out) const {
        std::vector<Vec> prepared;
        for(int i=0;i<count*2;i++) prepared.push_back(packed_input(inputs+i*N));
        Vec products[2]={Vec(m*m*m*m),Vec(m*m*m*m)};
        Vec sums[2]={Vec(size),Vec(size)},w(size);
        for(int u=0;u<m+2;u++) {
            for(auto &s:sums) std::fill(s.begin(),s.end(),0);
            for(int i=0;i<count;i++) {
                transform_weight(w,u,weights+size_t(i)*3*L*N);
                for(int lane=0;lane<2;lane++) {
                    auto &s=sums[lane];
                    const auto &c=prepared[2*i+lane];
                    for(size_t j=0;j<size;j++) s[j]=add(s[j],cube.product(w[j],c[j]),p);
                }
            }
            for(int lane=0;lane<2;lane++) collect(sums[lane],products[lane],u);
        }
        finish(products[0],out,true);
        finish(products[1],out+N,false);
    }
};
}
extern "C" int trace_triangle(int m,U p,U omega,const U *weights,const U *inputs,int count,U *out) {
    if (m<8 || m>64 || (m&(m-1)) || p<5 || p>=(U(1)<<61) || count<1 ||
        power(omega,m,p)!=p-1 || power(omega,2*m,p)!=1) return 1;
    try { Triangle(m,p,omega).evaluate(weights,inputs,count,out); }
    catch (const std::bad_alloc&) { return 2; }
    return 0;
}
