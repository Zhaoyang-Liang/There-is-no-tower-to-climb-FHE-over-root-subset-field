// Included after spectra.cpp. One work list per arithmetic stage.
// A stripe covers all operands for a fixed prime and physical lane.
// Once the whole stripe is ready, its output tasks become runnable.
#include <mutex>
#include <condition_variable>
#include <vector>
namespace pipeline64 {
constexpr size_t N=41664,F=341376;
struct Task { int row,kind,index; };
struct Pipe {
    const int nt,lanes,parts,groups,negative,nb;
    const U *p,*w,*in,*key,*hold,*weights;
    const int *order;
    U *tmp,*out,*direct;
    std::vector<Task> jobs;
    std::vector<int> left;
    int pending,rc=0;
    std::mutex mu;
    std::condition_variable cv;

    Pipe(const int* shape,const U* primes,const U* roots,const U* src,U* buffer,
         const int* cfg,const U* keys,U* dst,U* extra,const U* st):
      nt(shape[0]),lanes(shape[1]),parts(shape[2]),groups(shape[3]),negative(shape[4]),nb(shape[5]),
      p(primes),w(roots),in(src),key(keys),hold(extra),weights(st),order(cfg),tmp(buffer),out(dst),direct(extra),
      left(nt*lanes,parts),pending(nt*lanes*(parts+2*std::max(1,groups))) {
        if(nt<1||nt>32||lanes<1||lanes>8||parts<1||parts>128||groups<0||groups>4||
           nb>nt||nb<1||negative<0||negative>1||!key||!out||!p||!w||!in||!tmp||!hold||
           (groups && (lanes!=2||!order))||(!groups && (parts>15||!weights)))throw 1;
        jobs.reserve(pending);
        // Start long rows first. The base primes are listed low-level first.
        for(int row=nt*lanes-1;row>=0;--row)
            for(int t=parts-1;t>=0;--t)jobs.push_back({row,0,t});
    }
    int task(Task a)const{
        int row=a.row,j=row/lanes,l=row%lanes;
        U q=p[j],omega=w[j];
        U* specs=tmp+row*parts*F;
        if(a.kind==0)return rs_spectrum(64,q,omega,in+(row*parts+a.index)*N,0,specs+a.index*F);
        if(groups){
            int t=a.index,idx=(j*groups+t)*lanes+l;
            const int* h=order+35*t;
            if(a.kind==1)return rs_direct_pair(64,q,specs,parts,h+3,h[0],h[1],h[2],direct+idx*2*F);
            return rs_product_indexed(64,q,omega,specs,parts,h+3,h[0],h[1],2,h[2],key+j*F,out+idx*N);
        }
        int h=a.kind-1;
        const U *pub=key+j*parts*2*F;
        U *dest=out+(row*2+h)*N;
        if(j>=nb)return rs_relinearize(64,q,omega,specs,parts,h,pub,dest);
        const U *wt=reinterpret_cast<const U*>(weights[j]);
        return rs_coadd(64,q,omega,specs,parts,h,pub,dest,hold+(row*2+h)*F,wt,negative);
    }
    void worker(){
        while(true){
            Task a;
            {
                std::unique_lock<std::mutex> lk(mu);
                cv.wait(lk,[&]{return rc||pending==0||!jobs.empty();});
                if(rc||!pending)return;
                a=jobs.back();jobs.pop_back();
            }
            int r=task(a);
            bool notify=false;
            {
                std::lock_guard<std::mutex> lk(mu);
                if(r)rc=r;
                --pending;
                if(!a.kind&&!--left[a.row]){
                    for(int i=0;i<std::max(1,groups);i++){
                        jobs.push_back({a.row,1,i});
                        jobs.push_back({a.row,2,i});
                    }
                    notify=true;
                }
                notify|=(!pending||rc);
            }
            if(notify)cv.notify_all();
        }
    }
};
}
extern "C" void* rs_flow_create(const int* form,const U* p,const U* w,const U* src,U* tmp,
                    const int* cfg,const U* key,U* out,U* extra,const U* wt){
    try{return new pipeline64::Pipe(form,p,w,src,tmp,cfg,key,out,extra,wt);}catch(...){return nullptr;}
}
extern "C" void rs_flow_pump(void* plan) {
    auto &t=*static_cast<pipeline64::Pipe*>(plan);
    try{t.worker();}catch(...){
        {std::lock_guard<std::mutex> lk(t.mu);t.rc=50;}
        t.cv.notify_all();
    }
}
extern "C" int rs_flow_end(void* plan) {
    auto *t=static_cast<pipeline64::Pipe*>(plan);
    int rc=t->rc?t->rc:(t->pending?80:0);
    delete t;return rc;
}
