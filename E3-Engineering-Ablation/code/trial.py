def run(c,i,d):
    global phases
    phases=[]
    begin=time.monotonic()
    clean();checkhost()
    W.mkdir(mode=0o700);(W/'.owner').write_text(F.name)
    env=os.environ.copy();env.update(JOB=str(W),RECORD=str(d),SEED=str(i),SERIES=c,CASE='rs10',PYTHONDONTWRITEBYTECODE='1')
    with (d/'run.log').open('ab',buffering=0) as log:
        call('stage',env,d,log)
        flush()
        start=time.monotonic()
        call('keys',env,d,log)
        before=time.monotonic();flush();sync_time=time.monotonic()-before
        call('messages',env,d,log)
        if c.startswith('rs') or c=='j850':call('plan',env,d,log)
        case=F.parent/'results'/('rs10-'+str(i))
        assert (case/'success.json').exists(), 'missing matched reference'
        refdir=case/read(case/'success.json')['attempt']
        a=read(refdir/'pairing.json')
        b=read(d/'pairing.json')
        fields=('vector','public_hash','seed','h','J') if c=='rs_cut' else ('vector','public_hash','seed','h','J','cipher')
        assert all(a[k]==b[k] for k in fields), 'pair mismatch'
        if c=='j850':
            ref=out/label('rs74',i)
            if (ref/'success.json').exists():
                a=read(ref/read(ref/'success.json')['attempt']/'pairing.json')
                b=read(d/'pairing.json')
                assert all(a[k]==b[k] for k in ('cipher','public_hash','vector','seed')), 'pair mismatch'
        flush()
        call('online',env,d,log)
        if c.startswith('rs') or c=='j850':call('verify',env,d,log)
        call('collect',env,d,log)
    t=time.monotonic()
    if c.startswith('rs') or c=='j850':
        assert all(read(d/(kind+'_errors.json'))['sigma']==3.2 for kind in ('key','encryption'))
    reference=read(refdir/'measured.json')['output']
    actual=read(d/'measured.json')['output']
    dump(d/'agreement.json',dict(match=reference==actual,reference=reference,actual=actual))
    clean();flush()
    dump(d.parent/'success.json',dict(case=c,seed=i,attempt=d.name,utc=now(),elapsed_s=t-start,key_sync_cache_s=sync_time,cleanup_s=time.monotonic()-t,cycle_s=time.monotonic()-begin))
    os.sync()
