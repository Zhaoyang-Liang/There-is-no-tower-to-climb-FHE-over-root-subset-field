import sys,os,json,time,math,socket,gc
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def read(path):return json.loads(Path(path).read_text())
def save(path,obj):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_suffix('.partial');tmp.write_text(json.dumps(obj,indent=2,default=lambda x:x.item())+'\n');tmp.replace(path)
def check(value,message):
    if not value:raise ValueError(message)
