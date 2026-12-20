"""Replay masked checkpoint check.sh files inside fresh sandbox directories. Never source participant text on host."""
from pathlib import Path
import sys,os,subprocess as sp,tempfile,time,secrets,stat,concurrent.futures,queue
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def execute(root,files,alias,j,cpus,run='bash check.sh',gpu=False,full=False):
 need(re.fullmatch('[a-f0-9]{8}',alias)and j in (1,2,3,4) and len(cpus)>0,'assignment')
 if not files or run=='bash check.sh' and 'check.sh'not in files:return {'status':'no check.sh'}
 key='replay-'+alias+'-'+str(j)+'-'+secrets.token_hex(5)
 w=root/'compute/work'/key;w.mkdir(exist_ok=False)
 for s,b in files.items():
  f=Path(s);need(not f.is_absolute()and '..'not in f.parts and str(f)==s,'local path')
  p=w/f;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 arr=['taskset','-c',','.join(map(str,cpus))]
 if not gpu:arr+=['prlimit','--as='+str(48*1024**3),'--']
 arr+=['/usr/bin/python3','-I',root/'tools/isolated_compute.py','--work',w,'--papers',root/'compute/papers/replay']
 if full:arr+=['--network-input',root/'compute/network/full']
 arr+=['--timeout','1800','--','/bin/bash','--noprofile','--norc','-c',('#gpu\n' if gpu else '')+run]
 t=time.time();r=sp.run(arr,capture_output=True,timeout=3700)
 return dict(status='completed',code=r.returncode,start=t,seconds=time.time()-t,cmd=run,full=full,gpu=gpu,stdout=digest(r.stdout),stderr=digest(r.stderr),out=r.stdout[-5000:].decode(errors='replace'),err=r.stderr[-1500:].decode(errors='replace'),files={n:digest(v)for n,v in files.items()},artifacts={p.relative_to(w).as_posix():digest(p.read_bytes()) for p in w.rglob('*') if stat.S_ISREG(p.lstat().st_mode) and p.stat().st_size<128*1024**2})
def get(z,k,j):
 return {s:z['objects'][h].encode() for s,h in z['dirs'][k][j-1].items()}
def prepare(root):
 import shutil
 q=root/'compute/papers/replay'
 if not q.exists():shutil.copytree(root/'corpus/common',q)
 cfg=load(base/'freeze.json')
 from materialize import tree
 need(tree(q)==cfg['papers']and digest((root/'tools/isolated_compute.py').read_bytes())==cfg['files']['tools/isolated_compute.py'],'inputs')
if __name__=='__main__':
 root=Path(sys.argv[1]).resolve();prepare(root)
 z=load(study/'masked.json.gz')
 for k in sys.argv[2:]or sorted(z['dirs']):
  for j in range(1,5):
   r=execute(root,get(z,k,j),k,j,sorted(os.sched_getaffinity(0))[:3])
   print(k,j,r['status'],r.get('code'),r.get('stdout'),flush=True)
