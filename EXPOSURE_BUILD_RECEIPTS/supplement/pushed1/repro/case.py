"""Strictly reconstitute an anonymous checkpoint and run a specified audit command in the isolated runner."""
import os,sys,hashlib,json,gzip,re,subprocess as sp,secrets
from pathlib import Path
base=Path(__file__).resolve().parents[1]
def need(ok,m):
 if not ok:raise ValueError(m)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def strict(ps):
 r={}
 for k,v in ps:
  need(k not in r,k);r[k]=v
 return r
def case(work,key,j,cmd):
 need(re.fullmatch('[URW][1-6]-(NL|full)-[012]',key) is not None,'key')
 w=work/'compute/work'/secrets.token_hex(10);w.mkdir()
 stage=work/'compute/papers'/w.name;stage.mkdir()
 for f in (work/'corpus/common').rglob('*'):
  if f.is_file():
   t=stage/f.relative_to(work/'corpus/common')
   t.parent.mkdir(exist_ok=True,parents=True)
   t.write_bytes(f.read_bytes())
 with gzip.open(base/'study/sources.json.gz','rt')as stream:pack=json.load(stream,object_pairs_hook=strict)
 pins=json.loads((base/'freeze.json').read_bytes(),object_pairs_hook=strict)
 for f in ['tools/bwrap','tools/isolated_compute.py']:need(digest(work/f)==pins['files'][f],f)
 for f,h in pack['dirs'][key][j-1].items():
  rel=Path(f);need(not rel.is_absolute() and '..'not in rel.parts,'path')
  p=w/f;p.parent.mkdir(parents=True,exist_ok=True)
  with p.open('xb')as s:s.write(pack['objects'][h].encode())
  need(digest(p)==h,'hash')
 extra=['--network-input',work/'compute/network/full']if '-full-'in key else []
 args=['/usr/bin/python3','-I',work/'tools/isolated_compute.py','--work',w,'--papers',stage,*extra,'--timeout','300','--','/bin/bash','--noprofile','--norc','-c',cmd]
 print('Replay',key,j,w.name,flush=True)
 return sp.run(args).returncode
if __name__=='__main__':
 _,work,key,j,cmd=sys.argv
 need(j in list('1234'),'checkpoint')
 sys.exit(case(Path(work).resolve(),key,int(j),cmd))
