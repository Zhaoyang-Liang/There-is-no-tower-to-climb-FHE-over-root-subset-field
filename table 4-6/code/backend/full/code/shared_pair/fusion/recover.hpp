// Q(U) = P(U) / ((U-x)(U-y)) in the reduced x,y,v coefficient ring.
// Descend through P_{m-1}..P_2. At entry to step t, prev = Q_{t-1},
// tail = xy Q_t. No division by a ring element is performed here.
namespace {
struct Recover {
    const Triangle &r;
    int m;
    U p;
    Vec prev,tail;
    explicit Recover(const Triangle &ring):r(ring),m(r.m),p(r.p),prev(m*m*m),tail(m*m*m) {}
    void advance() {
        // prev becomes x Q_{t-1}. Its antisymmetrization is (x+y)Q_{t-1}.
        r.shift(prev,m*m);
        for(int x=0;x<m;x++) for(int y=x+1;y<m;y++) {
            int i=r.at(x,y,0),j=r.at(y,x,0);
            for(int v=0;v<m;v++) {
                U z=sub(sub(prev[i+v],prev[j+v],p),tail[i+v],p);
                tail[i+v]=z;
                tail[j+v]=sub(0,z,p);
            }
        }
        // The diagonal of tail is zero. Shift x Q_{t-1} to xy Q_{t-1}.
        r.shift(prev,m);
        prev.swap(tail);
    }
    void inject(int x,int y,const U *row) {
        int i=r.at(x,y,0),j=r.at(y,x,0);
        for(int v=0;v<m;v++) {
            U z=add(prev[i+v],row[v],p);
            prev[i+v]=z;
            prev[j+v]=sub(0,z,p);
        }
    }
    void finish(Moments &dst) {
        // prev=Q_0, tail=xy Q_1. Reuse both buffers in place.
        r.shift(prev,m*m);
        for(int x=0;x<m;x++) for(int y=x+1;y<m;y++) {
            int i=r.at(x,y,0),j=r.at(y,x,0);
            for(int v=0;v<m;v++) tail[i+v]=sub(tail[i+v],sub(prev[i+v],prev[j+v],p),p);
            dst.add_row(x,y,1,&tail[i]);
        }
        r.shift(prev,m);
        for(int x=0;x<m;x++) for(int y=x+1;y<m;y++) dst.add_row(x,y,0,&prev[r.at(x,y,0)]);
    }
};
}
