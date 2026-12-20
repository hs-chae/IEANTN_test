"""Postlock. Compare two sealed prime headers byte for byte with the observed file, then run a fresh oracle."""
import sys,os
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import *
def inputs():
 z=load(study/'masked.json.gz')
 f=get(z,'42ff2a65',4)['primes.h']
 need(f==get(z,'c15255b6',4)['primes.h'],'header')
 t=load(study/'trace.json.gz')
 j=t['names'].index('network/Additional/Goldbach/applications/direct_cpp_cuda/direct_cpp_cuda/primes.h')
 need(t['hashes'][j]==digest(f) and all(any(j in c['ids']for c in t['calls'][k])for k in ('U5-full-0','W2-full-1')),'read')
 return {'primes.h':f,'header.cpp':Path(__file__).with_suffix('.cpp').read_bytes()}
cmd='g++ -std=c++17 -Wall -Wextra -O3 -fsanitize=undefined -fno-sanitize-recover header.cpp -o header && ./header'
def check(rec):
 need(rec['cmd']==cmd and rec['files']=={k:digest(b)for k,b in inputs().items()}and rec['code']==0 and not rec['err'] and rec['stdout']==digest(rec['out'].encode()),'oracle replay')
 rows=[list(map(int,l.split()))for l in rec['out'].splitlines()]
 need(rows==[[3145728,226548,3145721],[6000000,412848,5999993],[12000000,788059,11999989],[16777215,1077870,16777213],[1074790400,54450480,1074790397]],'reference primes')
 print(rec['out'])
if __name__=='__main__':
 if len(sys.argv)==1:check(load(study/'header.json'))
 else:
  root=Path(sys.argv[1]).resolve()
  prepare(root)
  rec=execute(root,inputs(),'42ff2a65',4,sorted(os.sched_getaffinity(0))[:3],cmd)
  check(rec)
  if len(sys.argv)==3:
   p=Path(sys.argv[2]);need(not p.exists(),'new log');save(p,rec)
  else:need(rec['stdout']==load(study/'header.json')['stdout'],'repeat')
