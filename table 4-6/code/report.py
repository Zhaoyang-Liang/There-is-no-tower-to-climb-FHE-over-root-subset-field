"""Regenerate Tables 4--6 from archived aggregates, or Tables 4--5 from a new run."""
import argparse,csv,json,math
from pathlib import Path
DEFAULT=Path(__file__).resolve().parents[1]/'result'
def read(p):return json.loads(p.read_text())
def aggregate(workers):
    return dict(jobs=len(workers),compute_s=max(x['compute_end'] for x in workers)-min(x['compute_start'] for x in workers),program_s=max(x['end'] for x in workers)-min(x['start'] for x in workers),cpu_s=sum(x['cpu_s'] for x in workers),peak_rss_gib=max(x['peak_rss_bytes'] for x in workers)/2**30)
def table(folder,name,columns,rows):
    with (folder/(name+'.csv')).open('w',newline='') as f:
        writer=csv.writer(f);writer.writerow(columns);writer.writerows(rows)
    text=['| '+' | '.join(columns)+' |','| '+' | '.join(['---']*len(columns))+' |']
    text+=['| '+' | '.join(map(str,row))+' |' for row in rows]
    (folder/(name+'.md')).write_text('\n'.join(text)+'\n')
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--result',type=Path,default=DEFAULT);p.add_argument('--run',type=Path);p.add_argument('--output',type=Path);p.add_argument('--comparison',type=Path,help='Directory produced by experiment.py compare');a=p.parse_args();dest=a.output or a.comparison or a.run or a.result;dest.mkdir(parents=True,exist_ok=True)
    if a.comparison:
        t=read(a.comparison/'comparison.json')
        rows=[[label,*[f'{t[key][k]:.2f}' for k in ['compute_s','program_s','cpu_s','peak_rss_gib']]] for label,key in [('1 x 2','baseline'),(str(t['optimized']['jobs'])+' x 4','optimized')]]
        table(dest,'table6',['Jobs x cores/job','Compute (s)','Program (s)','CPU total (s)','Peak RSS (GiB)'],rows)
        print('Wrote F2 comparison to',dest);return
    if a.run:
        data=read(a.run/'timing-2.json');stages=data['stages'];precision=read(a.run/'precision.json');elapsed=data['elapsed_s']
    else:
        data=read(a.result/'table4-records.json');stages=[dict(name=x['name'],**aggregate(x['workers'])) for x in data['stages']];precision=read(a.result/'table5-records.json');elapsed=max(x['end'] for x in data['stages'][-1]['workers'])-min(x['start'] for x in data['stages'][0]['workers'])
    total=sum(x['compute_s'] for x in stages);program=sum(x['program_s'] for x in stages)
    rows=[[x['name'],x['jobs'],f"{x['compute_s']/60:.2f}",f"{100*x['compute_s']/total:.1f}",f"{x['program_s']/60:.2f}",f"{x['peak_rss_gib']:.2f}"] for x in stages]
    rows.append(['Sum',sum(x['jobs'] for x in stages),f'{total/60:.2f}','100.0',f'{program/60:.2f}','—'])
    table(dest,'table4',['Stage','Jobs','Compute (min)','Share (%)','Program (min)','Peak RSS (GiB)'],rows)
    table(dest,'table5',['Comparison','Minimum precision (bits)','RMS precision (bits)'],[[r['name'],f"{-math.log2(r['maximum']):.2f}",f"{-math.log2(r['rms']):.2f}"] for r in precision['rows']])
    if not a.run:
        t=read(a.result/'table6-records.json');b=t['baseline'];n=aggregate(t['optimized_workers'])
        table(dest,'table6',['Jobs x cores/job','Compute (s)','Program (s)','CPU total (s)','Peak RSS (GiB)'],[[label,*[f'{x[k]:.2f}' for k in ['compute_s','program_s','cpu_s','peak_rss_gib']]] for label,x in [('1 x 2',b),('5 x 4',n)]])
        assert t['matched_coefficients']==666624
    (dest/'timing-summary.json').write_text(json.dumps(dict(elapsed_s=elapsed,elapsed_min=elapsed/60,stage_program_min=program/60,gaps_min=(elapsed-program)/60),indent=2)+'\n')
    print('Wrote table CSV/Markdown files to',dest)
if __name__=='__main__':main()
