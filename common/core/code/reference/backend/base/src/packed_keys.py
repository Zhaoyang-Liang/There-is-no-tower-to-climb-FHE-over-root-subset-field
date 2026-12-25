"""Fixed-width public evaluation keys, one row decoded at a time.

All files contain public key material. Pickling transfers paths/metadata rather
than copies of the whole key family; each worker opens its own read-only mapping.
"""
import json,mmap,os
from pathlib import Path
import numpy as np

def write_rows(path,rows,modulus,n,nrows):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    meta=path.with_suffix('.json');data=path.with_suffix('.bin')
    if meta.exists() or data.exists():raise FileExistsError(str(path))
    width=(int(modulus).bit_length()+7)//8;count=0
    temporary=data.with_suffix('.partial')
    with temporary.open('xb') as f:
        for row in rows:
            if len(row)!=2 or any(len(c)!=n for c in row):raise ValueError('Wrong key row shape')
            for component in row:
                f.write(b''.join((int(v)%modulus).to_bytes(width,'little') for v in component))
            count+=1
        if count!=nrows:raise ValueError('Wrong number of key rows')
    os.replace(temporary,data)
    meta.write_text(json.dumps(dict(format='public-fixed-width-v1',n=n,rows=nrows,width=width,
                                    modulus=str(modulus),byteorder='little'),indent=2)+'\n')
    return PackedKeyRows(path)

class PackedKeyRows:
    def __init__(self,path):
        self.path=str(Path(path));self.metadata=json.loads(Path(path).with_suffix('.json').read_text())
        if self.metadata['format']!='public-fixed-width-v1':raise ValueError('Unknown key format')
        self._file=None;self._map=None

    def __len__(self):return self.metadata['rows']

    def __getstate__(self):return {'path':self.path,'metadata':self.metadata,'_file':None,'_map':None}

    def __getitem__(self,index):
        if not 0<=index<len(self):raise IndexError(index)
        n=self.metadata['n'];width=self.metadata['width'];size=n*width
        if self._map is None:
            self._file=Path(self.path).with_suffix('.bin').open('rb')
            if os.fstat(self._file.fileno()).st_size!=len(self)*2*size:raise ValueError('Truncated key file')
            self._map=mmap.mmap(self._file.fileno(),0,access=mmap.ACCESS_READ)
        components=[]
        for j in range(2):
            start=(index*2+j)*size;raw=self._map[start:start+size]
            components.append(np.asarray([int.from_bytes(raw[k:k+width],'little') for k in range(0,size,width)],dtype=object))
        return tuple(components)

    def close(self):
        if self._map is not None:self._map.close();self._map=None
        if self._file is not None:self._file.close();self._file=None
