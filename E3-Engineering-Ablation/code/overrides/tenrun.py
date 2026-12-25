import time as _tm,resource as _rs
def _mark():
    u=_rs.getrusage(_rs.RUSAGE_SELF)
    return (_tm.monotonic(),_tm.process_time(),u.ru_majflt,u.ru_inblock,u.ru_oublock)
initial_mark=_mark()
from cached import *
import resource,hashlib
from phase import fingerprint
outpath=Path('measured.json')
records.clear()
records.append(dict(stage="Setup",part="context_including_code_load",kind="offline",**diff(initial_mark,_mark())))
with watch('Setup','input_read_pack','offline'):
    cin=load_pickle(root/'input.pkl')['cipher']
    data=packed([[cin.c0,cin.c1]],q*q)
start=stamp()
ctx=Cached()
ready=stamp()
y=ctx.bootstrap(data)
end=stamp()
totals={name:{k:sum(v[k] for v in records if v['kind']==name) for k in ('wall_s','cpu_s','major_faults','in_blocks','out_blocks')}for name in ('online','offline','interface')}
result=dict(phase_counts=ctx.phase_info['counters'],output=fingerprint(y),level=10,logQ=math.log2(ctx.high),logScale=math.log2(r),active=cfg['S'],timings=records,totals=totals,creation=diff(start,ready),driver=diff(start,end),call_span=diff(ready,end),peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
np.save('output.npy',y,allow_pickle=False)
outpath.write_text(json.dumps(result,indent=2))
print(totals)
