from fiveenv import *
import shutil
base=S.parent.parent.parent;src=base/'m74-pilot'
def change(p,a,b):
    s=p.read_text();assert s.count(a)==1,(p,a);p.write_text(s.replace(a,b))
if profile in ('rs74','rs10'):
    f=W/'m74-pilot'
    for sub in ('','next','next/wide','next/dc24','next/depth10','next/fast10','next/cache10','next/cache10/bin'):
        dst=f/sub;dst.mkdir(parents=True,exist_ok=True)
        for p in (src/sub).iterdir():
            if p.suffix in ('.so','.py','.cpp','.hpp','.h') and p.is_file():
                if p.suffix=='.py':shutil.copy2(p,dst/p.name)
                else:(dst/p.name).symlink_to(p.resolve())
    for name in ('depth10','fast10','cache10'):
        for folder in ('private','results','logs'):(f/'next'/name/folder).mkdir()
    for name in ('dense-key-test','code','bin','tools'):(W/name).symlink_to(base/name)
    # Storage names are local to the empty per-seed directory. Key generation
    # takes place before any messages exist.
    m=f/'next/depth10/keymake.py'
    change(m,"(base/'input.pkl').read_bytes()","os.environ['SEED'].encode()")
    change(m,"Path('/dev/shm/rsbs-20261222')","Path('next/depth10/private')")
    # Separate page-in and checksum validation from public expansion.
    m=f/'next/cache10/seedrows.py'
    change(m,'    def one(self,i,k):','    def load_raw(self,i,k):')
    change(m,'        b=np.asarray(raw[32:-32])', '''        return raw
    def expand_raw(self,raw):
        b=np.asarray(raw[32:-32])''')
    change(m,'    def load(self):','''    def one(self,i,k):
        return self.expand_raw(self.load_raw(i,k))
    def load(self):''')
    change(m,"            with watch('Setup','map_and_expand','offline',digit=k):\n                pairs=parallel(lambda i:self.one(i,k),COUNT)", """            with watch('Setup','read_and_check','offline',digit=k):
                batch=parallel(lambda i:self.load_raw(i,k),COUNT)
            with watch('Setup','expand','offline',digit=k):
                pairs=parallel(lambda i:self.expand_raw(batch[i]),COUNT)""")
    change(m,"if self.sealed and i!=COUNT:", "if self.sealed and i!=COUNT:")
    m=f/'next/cache10/cached.py'
    change(m,"        with watch('Setup','relinearization_key','offline'):", """        with watch('Setup','read_relin','offline'):
            batch=[self.keys.load_raw(213,k) for k in range(4)]
        with watch('Setup','relinearization_key','offline'):""")
    # Reuse these just-read mappings at the original call site.
    change(m,'            keydata[\'relin\']=self.keys.relinearization()',"""            keydata["relin"]=np.concatenate([x for raw in batch for x in self.keys.expand_raw(raw)])
            del batch""")
    m=f/'next/dc24/two.py'
    change(m,"    offline(0,off)\n    offline(4,off)", """    for oi,which in [(0,'forward'),(4,'backward')]:
        offline(oi,off)""")
    m=f/'next/dc24/run.py'
    change(m,"    worker_start=process_time()", """    import resource
    before=resource.getrusage(resource.RUSAGE_SELF)
    worker_start=process_time()""")
    change(m,"    print('compiled',name,stats[name]['elapsed_s'],flush=True)", """    after=resource.getrusage(resource.RUSAGE_SELF)
    stats[name].update(major_faults=after.ru_majflt-before.ru_majflt,in_blocks=after.ru_inblock-before.ru_inblock,out_blocks=after.ru_oublock-before.ru_oublock)
    print('compiled',name,stats[name]['elapsed_s'],flush=True)""")
    # Include the module-level context creation in its own recorded interval.
    m=f/'next/dc24/two.py'
    change(m,'from run import *',"""import resource as _rs, time as _tm
def _sample():
    u=_rs.getrusage(_rs.RUSAGE_SELF)
    return (_tm.monotonic(),_tm.process_time(),u.ru_majflt,u.ru_inblock,u.ru_oublock)
_import_start=_sample()
from run import *""")
    change(m,'    io=stamp()',"""    _import_end=_sample()
    io=stamp()""")
    change(m,"off={'key_touch_input_read_and_pack':delta(io,stamp())}","off={'key_touch_input_read_and_pack':delta(io,stamp()),'context_including_code_load':delta(_import_start,_import_end)}")

    m=f/'next/dc24/two.py'
    change(m,"    off['ready_peak_rss_kib']=", """    import code_pages
    started=stamp()
    off['page_counts']=code_pages.prefetch()
    off['page_residency']=code_pages.protect()
    off['code_read']=delta(started,stamp())
    off['ready_peak_rss_kib']=""")

if os.environ['SERIES']=='j850':
    assert profile=='rs74'
    shutil.copy2(S.parent/'sh30.py',f/'next/sh30.py')
    change(f/'next/dc24/run.py','evalmod_radius=802',"evalmod_radius=cfg['J']+2")

variant=os.environ['SERIES']
m=f/'next/cache10/cached.py'
if variant=='rs_moves':
    change(f/'next/wide/residue_flow.py','if op.moved is not None:self.memo[a,l]=y','assert not self.memo')
elif variant=='rs_diagonal':
    change(m,'from diagonal import Diagonals','from diagonal import Diagonals,diag_reference')
    change(m,'                u=Diagonals(name,m,n,h)\n                assert np.shares_memory(u.scratch,workspace.pool())','                u=h')
    change(m,'        info=self.diaglog[name]=dict(plaintext_spectra_bytes=u.size)\n        return u.apply(name,y,m,n,info)','        return diag_reference(name,y,m,n,u)')
elif variant=='rs_weights':
    # Remove B1 -> B2 weight reuse, while keeping the rest of the schedule fixed.
    change(m,'        b2=Partial(b,4,z,m,D)',"        for k in range(2):self.compile(b,k,[0,1],'B2',W[2*k:2*k+2])\n        b2=Partial(b,4,z,m,D)")
    change(m,'self.keys.calls==[0,1,2,3,1,2,0,1,0,1]','self.keys.calls==[0,1,2,3,1,2,0,1,0,1,0,1]')
elif variant=='rs_digits':
    change(f/'next/wide/residues74.py',"op.direct_split=os.getenv('RS_DIGITS')=='1'",'op.direct_split=False')
else:raise ValueError(variant)
