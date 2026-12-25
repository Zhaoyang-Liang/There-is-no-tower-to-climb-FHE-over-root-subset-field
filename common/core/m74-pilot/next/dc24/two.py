"""Two actual refreshes with a ciphertext square and public offset.
No file access, decryption, console output or statistical analysis inside the measured chain.
"""
from run import *
from join_two import Between,arithmetic
import residues74,resource
from time import process_time
def stamp():
    u=resource.getrusage(resource.RUSAGE_SELF)
    return now(),process_time(),u.ru_majflt,u.ru_inblock,u.ru_oublock
def delta(a,b):
    return dict(zip(['wall_s','cpu_s','major_faults','in_blocks','out_blocks'],(y-x for x,y in zip(a,b))))
def eval_two():
    assert not (run/'summary.json').exists()
    assert (root/'evk.json').is_file()
    terminal=bool(cfg.get('terminal_unit'))
    if terminal:
        assert not cfg.get('scalar_exit',False)
        last=np.load(root/'B4last.npy',allow_pickle=False)
        assert last.dtype==np.int64 and last.shape==(1,N)
        h=last.astype(object)
        projections['last']=(Pair(packed(np.stack([h,np.zeros_like(h)],axis=1),q**3),0),int(max(map(abs,h.flat))))
    ordinary=bool(cfg.get('ordinary_entry'))
    cross=bool(cfg.get('cross'))
    if cross:
        assert ordinary and terminal and np.array_equal(last.astype(object),co.project)
        weight_scalar=round(maps['B']['mask_scale'])
    if ordinary:
        assert terminal and cfg['t0']==1
        pre=np.load(root/'G0.npy',allow_pickle=False)
        assert pre.dtype==np.int64 and pre.shape==(1,N)
        h=pre.astype(object)
        projections['G0']=(Pair(packed(np.stack([h,np.zeros_like(h)],axis=1),q*q),0),int(max(map(abs,h.flat))))
    io=stamp()
    ev.ek=parallel(lambda k:loadkey('trace-%03d'%k),213)
    ev.sq=loadkey('relin')
    cin=load_pickle(root/'input.pkl')['cipher']
    assert cin.modulus==(q*q if ordinary else q)
    initial=packed([[cin.c0,cin.c1]],cin.modulus)
    off={'key_touch_input_read_and_pack':delta(io,stamp())}
    t=stamp()
    ensure_primes(A,1<<1790);ensure_primes(eng.A148,1<<1210)
    off['raw_arithmetic']=arithmetic()
    off['primes']=delta(t,stamp())
    t=stamp();flow=residues74.prepare();off['phase']=delta(t,stamp())
    t=stamp();link=Between();off['link']=delta(t,stamp())
    offline(0,off)
    offline(4,off)
    if hasattr(eng.composed.lib,'fc_tail_pack'):
        import pack37
        t=stamp();off['packed_tail_blocks']=pack37.pack(eng);off['pack_tail']=delta(t,stamp())
    if os.getenv('RS_LIFT')=='1':
        import lift_stage
        t=stamp();lift_stage.prepare(eng,Q,E,M[-1],D);off['lift_setup']=delta(t,stamp())
    if os.getenv('RS_ENTRY')=='1':
        import entry_plan
        t=stamp();entry_plan.prepare(eng,Q,E,M[-1],D);off['entry_setup']=delta(t,stamp())
    if os.getenv('RS_DIAGONAL')=='1':
        import pre_diag
        t=stamp();fixed=pre_diag.Diagonals();off['diagonal_setup']=delta(t,stamp())
        off['diagonal_bytes']=fixed.size
        multiply=fixed.apply
    else:
        def multiply(name,y,m,n,stat):return diag(name,y,m,n)
    off['ready_peak_rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    (run/'offline.json').write_text(json.dumps(off,indent=2))
    shift=maps['F']['parameters']['skip_shifts'];bits=maps['B']['bits']
    scalar_exit=cfg.get('scalar_exit',False)
    if scalar_exit:assert int(co.project[0,0])==1 and not np.any(co.project[0,1:])
    captures={};stages=[];totals=[]
    tags=['F1','F2','F3','EvalMod','B1','B2','B3']
    print('all public tables ready, starting the uninterrupted chain',flush=True)
    op.profile=True
    data=initial
    start=stamp()
    for cycle in [1,2]:
        begin=stamp()
        for i,name in enumerate(tags):
            stat={}
            a=stamp()
            if i==0:
                if cycle==1 and ordinary:
                    detail={}
                    data=multiply('G0',data,q*q,q,detail)
                    stat['ordinary_to_weighted_s']=now()-a[0]
                    stat['conversion']=detail
                    captures['converted']=(data,q)
                m0=now()
                source=op.linear([(1,data)],Q)
                stat['mod_up_s']=now()-m0
                m=Q;y=action(0,source,Q,1,stat)
            elif i==1:
                lift=op.linear([(1<<shift[1],source)],Q)
                y=action(1,np.concatenate([y,lift]),Q,E,stat);m=Q//E
            elif i==2:
                lift=op.linear([(E<<shift[2],source)],Q)
                v=op.linear([(E,y)],Q)
                y=action(2,np.concatenate([v,lift]),Q,E,stat)
                t=now();y=multiply('phase',y,m,M[0],stat);m=M[0];stat['diagonal_s']=now()-t
            elif i==3:
                y,endpol,ss=residues74.evaluate(y,flow)
                m=M[-1]
                stat.update(polynomial_s=endpol-a[0],squares_s=ss)
            else:
                j=i-4
                if not j:
                    u=op.linear([(1,y[1]),(-1,y[0])],m)
                    v=op.linear([(1,y[0]),(1,y[1])],m)
                    y=entrance=multiply('entry',np.stack([u,v]),m,m,stat)
                    stat['entry_s']=now()-a[0]
                else:
                    bypass_shift=maps['B']['skip_shifts'][j] if 'skip_shifts' in maps['B'] else sum(bits[1:1+j])
                    bypass=op.linear([(1<<bypass_shift,entrance)],m,before=M[-1],den=M[-1]//m)
                    y=np.concatenate([y,bypass])
                y=action(i-1,y,m,D if j<2 else 1,stat)
                if j<2:m//=D
                else:
                    t=now()
                    if scalar_exit:
                        assert m==q**3
                        y=op.linear([(1,y)],q*q,before=m,den=q)
                        stat['scalar_exit']=True
                    else:
                        if cycle==1 and cross:
                            partner=op.linear([(weight_scalar,y)],q*q,before=q**3,den=q)
                            captures['partner']=(partner,q*q)
                            stat['partner_s']=now()-t
                        mask='last' if terminal and (cycle==2 or cross) else 'mask'
                        stat['exit']=mask
                        y=multiply(mask,y,m,q*q,stat)
                    m=q*q;stat['mask_s']=now()-t
            end=stamp()
            stages.append(dict(cycle=cycle,name=name,measure=delta(a,end),detail=stat))
            if i in (2,3,6):captures[f'cycle{cycle}-{name}']=(y,m)
        totals.append(delta(begin,stamp()))
        if cycle==1:
            stat={};a=stamp();data=link.operate(y,stat,partner=partner if cross else None)
            mid=delta(a,stamp())
            stages.append(dict(cycle=1,name='square-add',measure=mid,detail=stat))
            captures['square-add']=(data,q)
    total=delta(start,stamp())
    out=dict(m=A.m,N=N,slots=cfg['S'],layout=cfg['message_layout'],t0=cfg['t0'],log2Q=math.log2(Q),log2P=math.log2(P),log2QP=math.log2(Q*P),
        phase_profile=op.product_info,operation_counts=dict(op.stats),peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,threads=threads,
        individual=totals,link=mid,total=total,stages=stages)
    flags="RS_EDGE144 RS_NESTED RS_QUOTIENT RS_DIGITS RS_BATCH RS_HOLD RS_LIFT RS_ENTRY RS_SHORT RS_DIAGONAL RS_AUX48 RS_BORDER RS_COMMON_AUX RS_SPECTRAL_LIB RS_WEIGHT RS_ADD RS_SHARED RS_PAIR_LIB RS_FLOW_LIB RS_RAW_LIB RS_BATCH_LIB RS_MATRIX_LIB RS_GRAPH RS_TEAM OMP_WAIT_POLICY GOMP_SPINCOUNT GOMAXPROCS"
    out['implementation']={k:os.getenv(k) for k in flags.split()}
    out['spectral_words']=residues74.F
    out['trial']=os.environ['RS_TRIAL']
    out['implementation']['basis_sizes']=list(map(len,plan['bases']))
    out['terminal_unit']=terminal
    out['cross']=cross
    out['ordinary_entry']=ordinary
    out['initial_modulus_bits']=math.log2(cin.modulus)
    out['final_modulus_bits']=math.log2(m)
    if ordinary:
        t=stamp()
        expected=diag('G0',initial,q*q,q)
        actual=captures['converted'][0]
        assert np.array_equal(actual,expected)
        out['entry_reference']=dict(exact_coefficients=int(2*N),measure=delta(t,stamp()))
    if hasattr(op,'bank'):out['transforms']=op.bank.detail
    print('chain',totals,mid,total,flush=True)
    print('component times',[(k['name'],round(k['measure']['wall_s'],4))for k in stages],flush=True)
    (run/'summary.pending').write_text(json.dumps(out,indent=2))
    at=stamp()
    for name,(u,m) in captures.items():
        x={j:Cipher(a,b,m) for j,(a,b) in enumerate(unpacked(u))}
        if name in ('square-add','converted','partner'):x=x[0]
        save_pickle(run/(name+'.pkl'),dict(cipher=x))
    out['export_checkpoints']=delta(at,stamp())
    (run/'summary.pending').write_text(json.dumps(out,indent=2))
    (run/'summary.pending').replace(run/'summary.json')
if __name__=='__main__':eval_two()
