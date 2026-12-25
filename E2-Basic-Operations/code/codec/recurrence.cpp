// Same layout and five predecessors as internal/basis/plan.go. Index N denotes zero.
#include <cstdint>
extern "C" void inverse(int n, const int32_t* a, const double* s, long double* u) {
    for(int i=0;i<n;i++,a+=5) {
        for(int j=0;j<2;j++){
            long double v=s[2*i+j];
            v-=u[2*a[0]+j]; v-=u[2*a[1]+j];
            v+=u[2*a[2]+j]; v+=u[2*a[3]+j]; v+=u[2*a[4]+j];
            u[2*i+j]=v;
        }
    }
}
extern "C" void forward(int n, const int32_t* a, const int64_t* u, int64_t* s) {
    for(int i=0;i<n;i++,a+=5)
        s[i]=u[i]+u[a[0]]+u[a[1]]-u[a[2]]-u[a[3]]-u[a[4]];
}
