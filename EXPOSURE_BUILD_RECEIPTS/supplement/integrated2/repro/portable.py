"""Offline numerical replay without the private study inputs. Standalone launcher for archived source only."""
from pathlib import Path
import sys,os,shutil
sys.path.insert(0,str(Path(__file__).resolve().parent))
import replay
from common import *
def init(root,bwrap,rg):
 cfg=load(base/'freeze.json')
 root.mkdir(exist_ok=False)
 for d in ['records','tools','control','compute/work','compute/generic','compute/papers/replay']:(root/d).mkdir(parents=True,exist_ok=True)
 for k,f in [('bwrap',bwrap),('rg',rg),('isolated_compute.py',base/'tools/isolated_compute.py')]:
  need(digest(f.read_bytes())==cfg['files']['tools/'+k],'tool hash '+k)
  shutil.copy2(f,root/'tools'/k)
 print('Numerical-only staging directory created',root)
def check(root):
 cfg=load(base/'freeze.json')
 for k in ['bwrap','rg','isolated_compute.py']:
  f=root/'tools'/k
  need(f.is_file()and not f.is_symlink() and digest(f.read_bytes())==cfg['files']['tools/'+k],'launcher pin')
 for name in ['compute/generic','compute/papers/replay']:
  p=root/name
  need(p.is_dir() and not list(p.iterdir())and p.resolve()==p,'empty view')
def main():
 root=Path(sys.argv[1]).resolve()
 mode=sys.argv[2]
 if mode=='init':
  init(root,*map(Path,sys.argv[3:]));check(root);return
 check(root)
 pop=load(study/'packets.json');z=load(study/'masked.json.gz')
 a,=[a for a in pop if a.startswith(sys.argv[3])]
 i=int(sys.argv[4]);need(1<=i<=4,'checkpoint')
 cores=sorted(os.sched_getaffinity(0))[:3]
 log=root/'records'/(mode+'-'+a+'-'+str(i)+'.json')
 need(not log.exists(),'fresh destination required')
 if mode=='cpu':
  r=replay.execute(root,replay.get(z,a,i),a,i,cores)
  save(log,r)
  orig=load(study/'recheck.json.gz')[a][i-1]
  print(a,i,r['code'],r['stdout'],r['stdout']==orig['stdout'])
  need(r['code']==0,'nonzero execution, see '+str(log))
 elif mode=='header':
  import header
  need(a=='42ff2a65' and i==4,'header association')
  r=replay.execute(root,header.inputs(),a,i,cores,header.cmd)
  header.check(r)
  need(r['stdout']==load(study/'header.json')['stdout'],'independent header comparison')
  save(log,r)
 elif mode=='original':
  import originals
  need(i==4 and a in originals.inputs(),'unredacted rerun')
  r=replay.execute(root,originals.inputs()[a],a,i,cores)
  need(r['code']==0 and r['stdout']==load(study/'originals.json')[a]['stdout'],'unredacted output')
  save(log,r)
 elif mode in ['gpu','windows','split']:
  import accelerated as acc
  if mode=='split':
   from split import plan
   acc.plans=plan
  if mode=='windows':
   from wider import plan
   acc.plans=plan
  need(acc.run(root,a,i,log,cores)['finished'],'incomplete GPU')
 elif mode=='long':
  import long
  need(i==4,'only C4')
  long.prepare=check
  long.run(root,a,log)
 else:raise ValueError(mode)
if __name__=='__main__':main()
