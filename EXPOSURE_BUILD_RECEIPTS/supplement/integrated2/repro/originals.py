"""Rerun original, unredacted C4 programs whose directories had masked license or attribution strings."""
from pathlib import Path
import sys,os,concurrent.futures
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import *
m=load(study/'masked.json.gz');s=load(study/'sources.json.gz');h=load(study/'pathways.json');old=load(study/'recheck.json.gz')
def inputs():
 out={}
 for a,w in h.items():
  q=w['trial']
  x=get(m,a,4);y=get(s,q,8)
  dif={n for n in x if n not in ('Proof.md','Evidence.md')and x[n]!=y[n]}
  if dif:
   need(all(n.startswith('LICENSE')or n in ('sweep.cpp','grid.c')for n in dif),'source')
   out[a]=y
 need(set(out)=={'42ff2a65','e597ddcb','c15255b6','b9e7824a'},'unmasked')
 return out
def check(out):
 files=inputs()
 need(set(out)==set(files),'coverage')
 for a,b in out.items():
  need(b['files']=={n:digest(z)for n,z in files[a].items()} and b['cmd']=='bash check.sh' and type(b['code'])is int and b['code']==0,'execution')
  need(old[a][-1]['stdout']==b['stdout'],'changed stdout '+a)
 print('All 4 unredacted C4 routes match their masked replays')
if __name__=='__main__':
 if len(sys.argv)==1:check(load(study/'originals.json'))
 else:
  root=Path(sys.argv[1]).resolve();prepare(root)
  cpu=sorted(os.sched_getaffinity(0))
  def run(t):
   i,(a,f)=t
   return a,execute(root,f,a,4,cpu[i*3:i*3+3]or cpu[:3])
  with concurrent.futures.ThreadPoolExecutor(4)as pool:out=dict(pool.map(run,enumerate(inputs().items())))
  if len(sys.argv)==3:
   p=Path(sys.argv[2]);need(not p.exists(),'new log');save(p,out)
  check(out)
