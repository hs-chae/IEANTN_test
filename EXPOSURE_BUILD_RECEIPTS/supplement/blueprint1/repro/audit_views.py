"""Replay offline identity checks on researcher materials after generating them in a separate directory."""
from pathlib import Path
import json,gzip,sys,subprocess as sp,os,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
from materialize import tree
d=Path(sys.argv[1]).resolve(strict=True)
cfg=load(base/'freeze.json')
q=d/'corpus/common';f=d/'compute/network/full'
need(tree(q)==cfg['papers']and tree(f)==cfg['full'],'corpus')
for label,g in [('papers',q),('network',f)]:
 t=load(study/'trace.json.gz')
 for name,raw in zip(t['names'],t['hashes'],strict=True):
  if name.startswith(label+'/'):
   p=g/name.split('/',1)[1];need(p.resolve().is_relative_to(g) and digest(p.read_bytes())==raw,'read file')
docs={(name,line):sample[:600]for name,line,sample in load(q/'index/passages.json')}
for source in (load(study/'runs.json.gz'),load(study/'second.json.gz')):
 for group in ['trials','judges','challenges']:
  for k,b in source.get(group,{}).items():
   for a in b['calls']:
    for score,name,line,sha in a.get('returned',[]):
     need(digest(docs[name,line].encode())==sha,'index hit')
print('Material bytes and all reported local passages passed')
