"""Validate the separate RS encryption/decryption observations before using them in Table 3."""
from pathlib import Path
import hashlib,json,math
from codec_results import merge_codec

root=Path(__file__).resolve().parents[1]
src=root/'basic'/'crypt'
labels={'Encrypt':'crypt','Decrypt':'crypt','Encode':'codec','Decode':'codec'}

def merge_clients(data,seed):
    codec=merge_codec(data,seed)
    record=json.loads((root/'results'/'crypt'/f'rs10-{seed}.json').read_text())
    assert (record['series'],record['profile'],record['seed'])==('crypt','rs10',seed)
    assert record['N']==64824 and record['slots']==32412 and record['cores']==int(__import__('os').environ.get('WORKERS',48))
    assert record['scale']==codec['scale'] and record['full_width_checked'] is True
    assert record['vector']==codec['vector']
    assert record['coeff_hash']==codec['rows'][0]['coeff_hash']
    assert [r['level'] for r in record['rows']]==[10,5,1]
    for original,r in zip(data['rows'],record['rows'],strict=True):
        assert r['level']==original['level'] and math.isclose(r['logq'],original['logq'])
        assert r['exact_conversion'] is True
        assert abs(r['input_bits']-original['bits']['input'])<1e-9
        ts=r['times']
        assert set(ts)=={'Encrypt','Decrypt'}
        for timer in (ts['Encrypt'],ts['Decrypt'],r['sampling'],r['encrypt_core']):
            assert set(timer)=={'wall_s','cpu_s','major_faults','in_blocks','out_blocks'}
            assert all(math.isfinite(timer[k]) and timer[k]>0 for k in ('cpu_s','wall_s'))
            assert timer['out_blocks']==0 and timer['in_blocks']>=0 and timer['major_faults']>=0
        for field,t in ts['Encrypt'].items():
            assert math.isclose(t,r['sampling'][field]+r['encrypt_core'][field],abs_tol=1e-12,rel_tol=0)
        original['times'].update(ts)
    return record
