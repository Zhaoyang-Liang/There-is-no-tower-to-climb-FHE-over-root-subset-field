"""Cache seeded public rows once. Reuse scratch space across disjoint phases.

Start from m74-pilot with the existing depth10 and fast10 environments.
One evaluator owns one mutable 48-worker context. Calls must be serial.
"""
from run import *
from maps10 import common,backward,Partial,checkmem
from boot10 import Key
from diagonal import Diagonals
from seedrows import Store,HERE,memory_sample
import workspace, batcher, residues74, code_pages, gc, threading
from collections import Counter

def noop(*args):
    pass

class Cached:
    def __init__(self):
        assert Path(batcher.__file__).resolve()==(HERE/'batcher.py').resolve()
        assert __debug__ and threads==48
        self.lock=threading.Lock()
        self.samples=[]
        self.keys=Store()
        self.counts=Counter()
        self.ready=False
        self.observe('initial')
        self.keys.load()
        measured=self.keys.active()
        assert measured==self.keys.active()
        assert measured['expanded_batches']==4 and measured['expanded_trace_rows']==852
        assert measured['resident_mask_bytes']==measured['existing_mapped_payload_bytes']==4*213*N*width
        self.observe('mapped_and_expanded')
        with watch('Setup','configure_maps','offline'):
            self.a=common()
            self.b=backward(False)
            self.c=backward(True)
            assert [len(t.projection.ps) for t in (self.a,self.b,self.c)]==[36,20,19]
            assert all(t.projection.wire for t in (self.a,self.b,self.c))
            assert D**2*q**3*H==M[-1]
            self.high=q*r**10
        with watch('Setup','relinearization_key','offline'):
            ev.sq=Key()
            keydata['relin']=self.keys.relinearization()
            assert keydata['relin'].nbytes==rows*2*N*width
            keydata['relin'].flags.writeable=False
        with watch('Setup','native_spectra','offline'):
            workspace.pool()
            self.flow=residues74.prepare()
            assert np.shares_memory(op.bank.buf,workspace.pool())
            assert np.shares_memory(op.bank.hold,workspace.pool())
            assert not np.shares_memory(op.bank.buf,op.bank.hold)
            gc.collect()
        self.observe('evalmod_prepared')
        self.diag={}
        with watch('Setup','load_masks','offline'):
            g0=np.load(root/'G0.npy',allow_pickle=False)
            mask=np.load(root/'B4last.npy',allow_pickle=False)
            assert np.array_equal(mask.astype(object),co.project)
        for name,m,n,h in [('G0',q*q,q,g0),('phase',Q//E,M[0],co.diag),
                      ('entry',M[-1],M[-1],co.entry),('mask',q**3*H,self.high,mask)]:
            with watch('Setup','prepare_'+name,'offline'):
                u=Diagonals(name,m,n,h)
                assert np.shares_memory(u.scratch,workspace.pool())
                self.diag[name]=(m,n,u)
        with watch('Setup','protect_code','offline'):
            code_pages.protect()
        self.observe('ready')
        self.ready=True
    def observe(self,event):
        e=memory_sample(event)
        self.samples.append(e)
        assert not e.get('VmSwap',0)
        print('memory',event,'RSS/anonymous/available GiB',*[round(e[k]/2**20,2) for k in ('VmRSS','RssAnon','MemAvailable')],flush=True)
    def transform(self,name,y):
        m,n,u=self.diag[name]
        info=self.diaglog[name]=dict(plaintext_spectra_bytes=u.size)
        return u.apply(name,y,m,n,info)
    def project(self,a,k,label):
        p=a.projection
        size=(len(p.ps)+1)*self.keys.identity[4]*2*N*8
        checkmem(size+2**29)
        with watch(label,'project_keys','offline',digit=k):
            data=self.keys.get(k)
            # The projection reads a flat sequence. Each original contiguous
            # [b_i,a_i] pair is now two buffers in exactly the same order.
            assert __import__('keymake').W%p.W==0
            x=p.keys(data,N,width)
            assert x.nbytes==size
        self.observe(label+'.project.'+str(k))
        return x
    def compile(self,a,k,ids,label,W,projected=None):
        p=a.projection;h=len(p.ps)
        assert W.shape==(len(ids),h,*workspace.TAIL) and W.flags.c_contiguous
        x=projected if projected is not None else self.project(a,k,label)
        assert x.shape==(h+1,213*2*N)
        assert not np.shares_memory(W,x)
        # All slots in W are overwritten by fc_weights before consumption.
        checkmem((W.nbytes//h)+(1<<30))
        with watch(label,'compose_weights','offline',digit=k,blocks=ids):
            p.weights(x,[(j,a.blocks[v][0]) for j,v in enumerate(ids)],{j:a.blocks[v][1] for j,v in enumerate(ids)},k,W)
            L=p.exactlib
            L.fc_tail_pack.argtypes=[c.c_void_p]
            def task(t):
                i,j=divmod(t,h)
                assert L.fc_tail_pack(W[i,j].ctypes.data)==0
            parallel(task,h*len(W))
        self.observe(label+'.weights.'+str(k))
    def convert(self,data):
        with watch('conversion','G0','interface'):
            return self.transform('G0',data)
    def front(self,data):
        a=self.a
        shifts=eng.flat['skip_shifts']
        # Retain only the projection of digit 0 through the transition to F3.
        # The second slot holds, successively, skip1, three main rows, skip2
        # and the remaining main rows. The first slot is shared by F1--F3.
        first_extra=0 if self.counts['calls'] else 2*36*math.prod(workspace.TAIL)*8-op.bank.buf.nbytes-op.bank.hold.nbytes
        checkmem(first_extra + 2*37*213*2*N*8 + (1<<30))
        W=workspace.weights(2,36)
        z0=self.project(a,0,'F1')
        self.compile(a,0,[0,1],'F1',W,z0)
        with watch('F1','mod_raise'):
            src=op.linear([(1,data)],Q)
        f1=Partial(a,0,src,Q,1)
        f1.apply(W[:1],[(0,0)])
        y=f1.finish()
        with watch('F2','bypass'):
            v=np.concatenate([y,op.linear([(1<<shifts[1],src)],Q)])
        f2=Partial(a,1,v,Q,E)
        f2.apply(W,[(0,0),(1,0)])
        for k in (1,2,3):
            self.compile(a,k,[0],'F2',W[1:])
            f2.apply(W[1:],[(0,k)])
        y=f2.finish()
        with watch('F3','lift_and_bypass'):
            v=np.concatenate([op.linear([(E,y)],Q),op.linear([(E<<shifts[2],src)],Q)])
        f3=Partial(a,2,v,Q,E)
        f3.apply(W[1:],[(0,3)])
        f3.apply(W[:1],[(0,0)])
        self.compile(a,0,[2],'F3',W[1:],z0)
        del z0
        f3.apply(W[1:],[(2,0)])
        for k in (1,2):
            self.compile(a,k,[0],'F3',W[1:])
            f3.apply(W[1:],[(0,k)])
        y=f3.finish()
        del W
        with watch('F3','diagonal'):
            return self.transform('phase',y)
    def phase(self,y):
        op.stats.clear();op.product_info.clear()
        op.bank.detail.clear()
        start=stamp()
        z,fin,sq=residues74.evaluate(y,self.flow)
        end=stamp()
        records.append(dict(stage='EvalMod',part='native',kind='online',**diff(start,end)))
        assert len(sq)==6 and len(op.product_info)==13 and op.stats['projection_pass']==19
        self.phase_info=dict(polynomial_s=fin-start[0],squares_s=sq,offset_s=end[0]-fin-sum(sq),
                             profile=list(op.product_info),counters=dict(op.stats))
        return z
    def back(self,y,observe):
        b=self.b;m=M[-1]
        with watch('B1','entry'):
            u=op.linear([(1,y[1]),(-1,y[0])],m)
            v=op.linear([(1,y[0]),(1,y[1])],m)
            entrance=self.transform('entry',np.stack([u,v]))
        observe('entry',entrance)
        W=workspace.weights(4,20)
        for k in range(2):self.compile(b,k,[0,1],'B1',W[2*k:2*k+2])
        b1=Partial(b,3,entrance,m,D)
        for k in range(2):b1.apply(W[2*k:2*k+1],[(0,k)])
        y=b1.finish();m//=D
        with watch('B2','bypass'):
            skip=op.linear([(1<<maps['B']['skip_shifts'][1],entrance)],m,before=M[-1],den=D)
            z=np.concatenate([y,skip])
        b2=Partial(b,4,z,m,D)
        for k in range(2):b2.apply(W[2*k:2*k+2],[(0,k),(1,k)])
        y=b2.finish();del W
        observe('B2',y)
        m=M[-1]//D**2
        b=self.c
        with watch('B3','bypass'):
            skip=op.linear([(1<<maps['B']['skip_shifts'][2],entrance)],m,before=M[-1],den=D**2)
            z=np.concatenate([y,skip])
        b3=Partial(b,5,z,m,1)
        W=workspace.weights(2,19)
        for k in range(2):
            self.compile(b,k,[0,1],'B3',W)
            b3.apply(W,[(0,k),(1,k)])
        y=b3.finish()
        del W
        with watch('B3','mask_and_final_scale'):
            return self.transform('mask',y)
    def bootstrap(self,data,observe=noop):
        if not self.lock.acquire(False):raise RuntimeError('This evaluator is already in use')
        try:
            assert self.ready and data.shape==(1,2,N,extent(q*q))
            self.diaglog={}
            self.keys.calls.clear()
            z=self.convert(data);observe('G0',z)
            z=self.front(z);observe('F3',z)
            z=self.phase(z);observe('EvalMod',z)
            z=self.back(z,observe);observe('B3',z)
            assert z.shape==(1,2,N,extent(self.high))
            assert self.keys.calls==[0,1,2,3,1,2,0,1,0,1]
            self.counts['calls']+=1
            return z
        finally:
            # No input-dependent products may survive in the memo for a later input.
            self.flow.memo.clear()
            self.flow.memo_q.clear()
            op.moved.clear()
            self.lock.release()

