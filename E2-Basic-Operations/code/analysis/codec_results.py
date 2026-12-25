"""Read only the ten additional, key-free RS trials. Keep the original runs intact."""
from pathlib import Path
import json,hashlib,math

def merge_codec(data,seed):
    root=Path(__file__).resolve().parents[1]
    src=root/'basic'/'codec'
    record=json.loads((root/'results'/'codec'/f'rs10-{seed}.json').read_text())
    assert (record['series'],record['profile'],record['seed'])==('codec','rs10',seed)
    assert record['vector']==data['vector'] and data['slots']==record['slots']==32412
    assert record['N']==data['config']['N']==64824 and record['cores']==int(__import__('os').environ.get('WORKERS',48))
    assert record['scale']==34359738421 and math.isclose(math.log2(record['scale']),data['config']['LogScale'])
    assert record['checks']['schur_exact'] and record['checks']['max_delta']==record['checks']['rounding_differences']==0
    assert [r['level'] for r in record['rows']]==[10,5,1]
    assert len({r['coeff_hash'] for r in record['rows']})==1
    for old,new in zip(data['rows'],record['rows'],strict=True):
        assert old['level']==new['level'] and math.isclose(old['logq'],new['logq'])
        assert 0<new['max_error']<.01 and math.isclose(new['bits'],-math.log2(new['max_error']))
        assert set(new['times'])=={'Encode','Decode'}
        for v in new['times'].values():
            assert all(math.isfinite(v[k]) and v[k]>0 for k in ('cpu_s','wall_s'))
            assert v['out_blocks']==0
        old['times'].update(new['times'])
    return record
