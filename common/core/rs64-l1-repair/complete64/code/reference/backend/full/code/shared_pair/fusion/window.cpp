// Emit a range of v-moments directly from the inverse NTT rows.
// No (x,y,u,v) product tensor is stored. Only two diagonal arrays are needed.
#include "../triangular.cpp"
#include "direct.hpp"

namespace {
struct Moments {
    const Triangle& ring;
    int m,first,width,orders;
    U p;
    U *out;
    Vec dx,du;
    const std::vector<int>& oriented;
    Moments(const Triangle &r,int start,int count,bool scalar,U *target,const std::vector<int> &lookup):
        ring(r),m(r.m),first(start),width(count),orders(scalar?1:3),p(r.p),out(target),
        dx(m*m*m),du(m*m*m),oriented(lookup) {
        std::fill_n(out,orders*width*r.N,0);

    }
    void add_row(int x,int y,int t,const U *row) {
        // t is the exponent of u before reduction; the two possible high
        // powers are folded while accepting the slice.
        for(int a=0;a<orders;a++) {
            int power=t+a;
            for(int choice=0;choice<=(power>=m);choice++) {
                int u=power<m?power:power-m+choice;
                int sign=oriented[ring.at(x,y,u)];
                if(!sign) continue;
                int slot=std::abs(sign)-1;
                bool twice=power>=m && !choice;
                bool negative=(sign<0)!=twice;
                for(int j=0;j<width;j++) {
                    int b=first+j;
                    U z=mul(m-1,row[m-1-b],p);
                    if(!b) z=add(z,mul(m,row[0],p),p);
                    else z=sub(z,mul(2*m,row[m-b],p),p);
                    if(twice) z=add(z,z,p);
                    U &value=out[(orders*j+a)*ring.N+slot];
                    value=negative?sub(value,z,p):add(value,z,p);
                }
            }
        }
        for(int choice=0;choice<=(t>=m);choice++) {
            int u=t<m?t:t-m+choice;
            for(int v=0;v<m;v++) {
                U z=row[v];
                if(t>=m && !choice) z=sub(0,add(z,z,p),p);
                U minus=sub(0,z,p);
                ring.scatter(dx,ring.at(0,y,u),m*m,x+v,z);
                ring.scatter(dx,ring.at(0,x,u),m*m,y+v,minus);
                ring.scatter(du,ring.at(x,y,0),1,u+v,z);
                ring.scatter(du,ring.at(y,x,0),1,u+v,minus);
            }
        }
    }
    // Direct giant jump to the first requested exponent; at most one fold.
    void jump(Vec &z,int stride) const {
        if(!first) return;
        Vec tmp(z.size());
        for(int base=0;base<int(z.size());base+=m*stride)
            for(int r=0;r<stride;r++) for(int j=0;j<m;j++)
                ring.scatter(tmp,base+r,stride,first+j,z[base+r+j*stride]);
        z.swap(tmp);
    }
    void correct() {
        jump(dx,m*m);
        jump(du,1);
        Vec correction(m*m*m);
        for(int j=0;j<width;j++) {
            if(j) {
                ring.shift(dx,m*m);
                ring.shift(du,1);
            }
            for(int x=0;x<m;x++) for(int y=0;y<m;y++) for(int u=0;u<m;u++) {
                int pos=ring.at(x,y,u);
                correction[pos]=add(sub(dx[pos],dx[ring.at(y,x,u)],p),du[pos],p);
            }
            for(int a=0;a<orders;a++) {
                if(a) ring.shift(correction,1);
                for(int id=0;id<ring.N;id++) {
                    auto t=ring.triples[id];
                    int x=t[0],y=t[1],u=t[2];
                    U z=add(add(correction[ring.at(x,y,u)],correction[ring.at(y,u,x)],p),
                            correction[ring.at(u,x,y)],p);
                    U &value=out[(orders*j+a)*ring.N+id];
                    value=sub(value,z,p);
                }
            }
        }
    }
};

}
#include "recover.hpp"
namespace {
struct Window : Triangle {
    Window(int m,U p,U omega):Triangle(m,p,omega) {
#ifndef FULL_SLICES
        // U^m contributes only to positions 0 and 1. Of U^(m+1)=U^2-2U
        // only the U^2 term needs to be added before recovering 0 and 1.
        slices[2].insert(slices[2].end(),slices[m+1].begin(),slices[m+1].end());
#endif
    }
    void evaluate_window(const U* weights,const U* inputs,int input_count,int output_count,
                         const int *edges,int edge_count,int first,int width,U* out,
                         U omega=0,const U *diag=nullptr,const int *map=nullptr,int entries=0,
                         U *direct=nullptr) const {
        int lanes=first?1:2;
        std::vector<Vec> prepared;
        for(int i=0;i<input_count;i++) for(int l=2-lanes;l<2;l++)
            prepared.push_back(packed_input(inputs+(2*i+l)*N));
        if(entries) Direct(*this,omega).apply(diag,prepared,map,entries,output_count,direct);
        const auto& r=*this;
        std::vector<int> oriented(m*m*m);
        for(int id=0;id<r.N;id++) {
            auto t=r.triples[id];
            for(int j=0;j<3;j++) {
                int i=t[j],k=t[(j+1)%3],l=t[(j+2)%3];
                oriented[r.at(i,k,l)]=id+1;
                oriented[r.at(k,i,l)]=-id-1;
            }
        }
        std::vector<Moments> moments;
        moments.reserve(output_count*lanes);
        for(int i=0;i<output_count;i++) {
            if(!first) {
                moments.emplace_back(*this,0,1,true,out,oriented);
                out+=N;
            }
            moments.emplace_back(*this,first,width,false,out,oriented);
            out+=3*width*N;
        }
        std::vector<Vec> sums(output_count*lanes,Vec(size));
        Vec w(size);
#ifdef FULL_SLICES
        for(int u=0;u<m+2;u++) {
#else
        std::vector<Recover> buffers;
        buffers.reserve(sums.size());
        for(size_t j=0;j<sums.size();j++) buffers.emplace_back(*this);
        for(int u=m-1;u>=2;u--) {
#endif
            for(auto &s:sums) std::fill(s.begin(),s.end(),0);
            int last=-1;
            for(int j=0;j<edge_count;j++) {
                const int *edge=edges+4*j;
                if(last!=edge[0]) {
                    last=edge[0];
                    transform_weight(w,u,weights+size_t(last)*3*L*N);
                }
                for(int lane=0;lane<lanes;lane++) {
                    auto &s=sums[edge[2]*lanes+lane];
                    const auto &c=prepared[edge[1]*lanes+lane];
                    if(edge[3]>0) {
                        for(size_t k=0;k<size;k++) s[k]=add(s[k],cube.product(w[k],c[k]),p);
                    } else {
                        for(size_t k=0;k<size;k++) s[k]=sub(s[k],cube.product(w[k],c[k]),p);
                    }
                }
            }
            for(size_t j=0;j<sums.size();j++) {
#ifndef FULL_SLICES
                if(u<m-1) buffers[j].advance();
#endif
                collect_rows(sums[j],[&](int x,int y,const U *row){
                    moments[j].add_row(x,y,u,row);
#ifndef FULL_SLICES
                    buffers[j].inject(x,y,row);
#endif
                });
            }
        }
#ifndef FULL_SLICES
        for(size_t j=0;j<sums.size();j++) buffers[j].finish(moments[j]);
#endif
        for(auto &z:moments) z.correct();
    }
};
}
extern "C" int trace_window(int m,U p,U omega,const U *weights,int weight_count,
                           const U *inputs,int input_count,int output_count,
                           const int *edges,int count,int first,int width,U *out) {
    if(m<8 || m>64 || (m&(m-1)) || p<5 || p>=(U(1)<<61) || count<1 ||
       first<0 || width<1 || first+width>m-3 || power(omega,m,p)!=p-1) return 1;
    for(int j=0;j<count;j++) {
        auto row=edges+4*j;
        if(row[0]<0 || row[0]>=weight_count || row[1]<0 || row[1]>=input_count ||
           row[2]<0 || row[2]>=output_count || (row[3]!=1 && row[3]!=-1)) return 2;
    }
    try { Window(m,p,omega).evaluate_window(weights,inputs,input_count,output_count,
                                            edges,count,first,width,out); }
    catch (const std::bad_alloc&) {return 3;}
    return 0;
}

extern "C" int trace_direct(int m,U p,U omega,const U *weights,int weight_count,
                           const U *inputs,int input_count,int output_count,
                           const int *edges,int count,int width,U *out,
                           const U *diag,int ids,const int *map,int entries,U *direct) {
    if(m<8 || m>64 || (m&(m-1)) || p<5 || p>=(U(1)<<61) || count<1 ||
       width<1 || width>m-3 || power(omega,m,p)!=p-1 || entries<1) return 1;
    for(int family=0;family<2;family++) for(int j=0;j<(family?entries:count);j++) {
        auto row=(family?map:edges)+4*j;
        if(row[0]<0 || row[0]>=(family?ids:weight_count) || row[1]<0 || row[1]>=input_count ||
           row[2]<0 || row[2]>=output_count || (row[3]!=1 && row[3]!=-1)) return 2;
    }
    try { Window(m,p,omega).evaluate_window(weights,inputs,input_count,output_count,
                                  edges,count,0,width,out,omega,diag,map,entries,direct); }
    catch (const std::bad_alloc&) {return 3;}
    catch (int) {return 4;}
    return 0;
}
