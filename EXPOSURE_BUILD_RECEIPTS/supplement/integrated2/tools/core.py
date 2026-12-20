from pathlib import Path
import sys,time,subprocess as sp,os,json,concurrent.futures as cf,graphlib,hashlib
sys.path.insert(0,'/network/tools')
from prove import header
r=Path('/network/upstream');d=Path('/work/build');d.mkdir()
env=dict(os.environ,LEAN_PATH=str(d)+':'+os.environ['LEAN_PATH'])
f={'.'.join(p.relative_to(r).with_suffix('').parts):p for p in [r/'IEANTN.lean',*(r/'IEANTN').rglob('*.lean')]}
g=graphlib.TopologicalSorter({k:[v for v in header(p.read_text())if v.startswith('IEANTN')]for k,p in f.items()});g.prepare()
def make(k):
 p=f[k];o=(d/p.relative_to(r)).with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
 b=time.time()
 v=sp.run(['lean','-j2','-R',r,p,'-o',o],env=env,cwd=r,capture_output=True)
 (d/(k+'.log')).write_bytes(v.stdout+v.stderr)
 if v.returncode:raise RuntimeError(k,v.stdout[-600:],v.stderr[-300:])
 print(json.dumps([k,hashlib.sha256(p.read_bytes()).hexdigest(),hashlib.sha256(o.read_bytes()).hexdigest(),time.time()-b]),flush=True)
 return k
with cf.ThreadPoolExecutor(18)as ex:
 jobs=set()
 while g.is_active():
  jobs.update(ex.submit(make,k)for k in g.get_ready())
  done,jobs=cf.wait(jobs,return_when=cf.FIRST_COMPLETED)
  for x in done:g.done(x.result())
