"""Single public bootstrap of the saved core input. Timings exclude key work, conversion and validation."""
from maps10 import *
import hashlib
out=run/'private'
out.mkdir(mode=0o700,exist_ok=True)
def save(part,**arrays):
    target=out/(part+'.npz')
    h={k:hashlib.sha256(np.ascontiguousarray(a)).hexdigest() for k,a in arrays.items()}
    meta=dict(keys=keys.tag,records=records,hashes=h,profile=op.product_info)
    tmp=out/(part+'-partial.npz')
    np.savez(tmp,**arrays);tmp.replace(target)
    t=out/(part+'-partial.json');t.write_text(json.dumps(meta));t.replace(out/(part+'.json'))
def restore(part):
    path=out/(part+'.json')
    if not path.exists():return None
    meta=json.loads(path.read_text())
    assert meta['keys']==keys.tag
    records[:]=meta['records'];op.product_info[:]=meta['profile']
    with np.load(out/(part+'.npz'),allow_pickle=False) as src:
        data={k:a for k,a in src.items()}
    assert meta['hashes']=={k:hashlib.sha256(np.ascontiguousarray(a)).hexdigest() for k,a in data.items()}
    print('restored',part,flush=True)
    return data
def maskproduct(y,coeff,m,phase_map=False):
    h=coeff.astype(object)
    plain=Pair(packed(np.stack([h,np.zeros_like(h)],axis=1),m),0)
    return op.raw([(Pair(y,0),plain)],m,False,int(max(map(abs,h.flat))))
def run_front():
    a=common()
    shifts=eng.flat['skip_shifts']
    with watch('conversion','load','offline'):
        cin=load_pickle(root/'input.pkl')['cipher']
        assert cin.modulus==q*q
        data=packed([[cin.c0,cin.c1]],q*q)
        G0=np.load(root/'G0.npy',allow_pickle=False)
        saved=load_pickle(base/'formal-two-1/converted.pkl')['cipher']
    with watch('conversion','G0','interface'):
        z=maskproduct(data,G0,q*q)
        data=op.linear([(1,z[:,:2])],q,before=q*q,den=q)
    assert np.array_equal(data,packed([[saved.c0,saved.c1]],q))
    # The same row-zero key serves all three maps.
    bank=prepare_row(a,0,[0,1,2],'F1')
    with watch('F1','mod_raise'):
        src=op.linear([(1,data)],Q)
    f1=Partial(a,0,src,Q,1)
    f1.apply(bank[:1],[(0,0)])
    y=f1.finish()
    with watch('F2','bypass'):
        v=np.concatenate([y,op.linear([(1<<shifts[1],src)],Q)])
    f2=Partial(a,1,v,Q,E)
    f2.apply(bank[:2],[(0,0),(1,0)])
    # Keep the three public tables in this allocation. All three reside in RAM.
    for k in (1,2,3):
        w=prepare_row(a,k,[0],'F2')
        f2.apply(w,[(0,k)])
        if k!=3:del w
    y=f2.finish()
    with watch('F3','lift_and_bypass'):
        v=np.concatenate([op.linear([(E,y)],Q),op.linear([(E<<shifts[2],src)],Q)])
    f3=Partial(a,2,v,Q,E)
    f3.apply(w,[(0,3)]);del w
    f3.apply(bank[:1],[(0,0)])
    f3.apply(bank[2:],[(2,0)]);del bank
    for k in (1,2):
        w=prepare_row(a,k,[0],'F3')
        f3.apply(w,[(0,k)]);del w
    y=f3.finish()
    with watch('F3','diagonal'):
        m=Q//E
        z=maskproduct(y,co.diag,m)
        y=np.stack([op.linear([(1,z[1,:2]),(sign,z[0,:2])],M[0],before=m,num=M[0],den=m) for sign in (1,-1)])
    save('front',y=y)
    return y
class Key:
    path='relin'
    metadata=dict(width=width,modulus=Q*P)
    def __len__(self):return rows
def relin():
    ev.sq=Key()
    keydata['relin']=np.concatenate([expand(213,k) for k in range(rows)])
    assert keydata['relin'].nbytes==rows*2*N*width
def run_eval(y):
    with watch('EvalMod','load_square','offline'):
        relin()
    with watch('EvalMod','degree119'):
        first=Pair(op.linear([(2,y)],M[0]),0)
        z=factor_program.evaluate(op,None,first)
    for j in range(6):
        with watch('EvalMod','square',position=j+1):z=op.mul([(z,z)])
    assert z.l==13
    with watch('EvalMod','offset'):
        y=op.offset(z,-int(op.S[-1])).data
    save('eval',y=y)
    return y
def run_back(y):
    prev=restore('back2')
    if prev is None:
        b=backward(False)
        m=M[-1]
        with watch('B1','entry'):
            u=op.linear([(1,y[1]),(-1,y[0])],m)
            v=op.linear([(1,y[0]),(1,y[1])],m)
            entrance=op.linear([(1,maskproduct(np.stack([u,v]),co.entry,m)[:,:2])],m)
        bank=[prepare_row(b,k,[0,1],'B1') for k in range(2)]
        b1=Partial(b,3,entrance,m,D)
        for k in range(2):b1.apply(bank[k][:1],[(0,k)])
        y=b1.finish();m//=D
        with watch('B2','bypass'):
            skip=op.linear([(1<<maps['B']['skip_shifts'][1],entrance)],m,before=M[-1],den=D)
            z=np.concatenate([y,skip])
        b2=Partial(b,4,z,m,D)
        for k in range(2):b2.apply(bank[k],[(0,k),(1,k)])
        y=b2.finish();del bank
        save('back2',y=y,entrance=entrance)
    else:y,entrance=prev['y'],prev['entrance']
    m=M[-1]//D**2
    b=backward(True)
    with watch('B3','bypass'):
        skip=op.linear([(1<<maps['B']['skip_shifts'][2],entrance)],m,before=M[-1],den=D**2)
        z=np.concatenate([y,skip])
    b3=Partial(b,5,z,m,1)
    for k in range(2):
        w=prepare_row(b,k,[0,1],'B3')
        b3.apply(w,[(0,k),(1,k)]);del w
    y=b3.finish()
    with watch('B3','read_mask','offline'):
        mask=np.load(root/'B4last.npy',allow_pickle=False)
        assert np.array_equal(mask.astype(object),co.project)
    with watch('B3','mask'):
        pre=maskproduct(y,mask,m)[:,:2]
    with watch('B3','final_scale'):
        high=q*r**10
        assert m==q**3*H and high*q*q==m*r
        y=op.linear([(1,pre)],high,before=m,num=r,den=q*q)
    save('boot',pre=pre,y=y)
    return y
def main():
    assert (run/'results/keygen.json').exists() and keys.tag==json.loads((run/'results/keygen.json').read_text())['tag']
    print('plans',describe(),flush=True)
    if not (out/'boot.json').exists():
        state=restore('eval')
        if state is None:
            data=restore('front')
            v=run_front() if data is None else data['y']
            y=run_eval(v)
        else:y=state['y']
        run_back(y)
    u=restore('boot')
    assert u['y'].shape==(1,2,N,extent(q*r**10))
    totals={}
    for kind in ('online','offline','interface'):
        totals[kind]={k:sum(v[k] for v in records if v['kind']==kind) for k in ('wall_s','cpu_s','major_faults','in_blocks','out_blocks')}
    result=dict(totals=totals,plans=describe(),measure=records,product_info=op.product_info,peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        parameters=dict(N=N,slots=cfg['S'],q=q,r=r,logQ=math.log2(Q),logP=math.log2(P),logQP=math.log2(Q*P),logOut=math.log2(q*r**10),logScale=math.log2(r),
                        levels=10,core_input=math.log2(q),internal=[math.log2(m) for m in M],switch_bits=[math.log2(k) for k in op.L],h=cfg['h']))
    (run/'results/boot.json').write_text(json.dumps(result,indent=2))
    print('total',totals,flush=True)
if __name__=='__main__':main()

