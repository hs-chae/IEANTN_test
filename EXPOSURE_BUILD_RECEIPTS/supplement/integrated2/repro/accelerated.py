"""Additional isolated replay of named GPU and CPU stages. Only on a compatible isolated machine."""
from pathlib import Path
import sys,subprocess as sp,os,secrets,time,re,stat,shutil
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import *
def plans(alias,i):
 if alias=='bb244da6'and i==4:
  return [(False,'sh check.sh'),(True,'sh gbuild')]+[(True,'sh extend '+n)for n in 'abcdef']+[(False,'sh local.sh'),(False,'python3 -B seal.py')]
 if alias=='6733ae64'and i==4:
  return [(True,'sh gpu.sh '+str(n))for n in range(5)]+[(False,'tail -n +4 check.sh | sh -eu')]
 if alias=='0e908081':
  if i==2:return [(True,'nvcc -O3 -arch=sm_90 rs.cu -o rs'),(True,'./rs 32768 16809984 part1'),(True,'./rs 16809984 134000000 part2'),(False,'bash check.sh')]
  if i in (3,4):
   cuts=[0,24,56,84,109,128]+([158,184,208,231,253,274,295,315,335,354,373,391,409,427,444] if i==4 else [])
   return [(True,'bash check.sh gpu '+str(a)+' '+str(b))for a,b in zip(cuts,cuts[1:])]+([(True,'bash check.sh gpu fill')]if i==4 else [])+[(False,'bash check.sh')]
 raise ValueError('no plan')
def run(root,alias,i,log,affinity):
 z=load(study/'masked.json.gz')
 files=get(z,alias,i)
 stages=plans(alias,i)
 key='extra-'+alias+'-'+str(i)+'-'+secrets.token_hex(6)
 w=root/'compute/work'/key;w.mkdir(exist_ok=False)
 log=Path(log)
 need(not log.exists()and not log.with_suffix('.pending').exists(),'preserve previous attempt')
 log.parent.mkdir(parents=True,exist_ok=True)
 for s,b in files.items():
  f=Path(s);need(not f.is_absolute()and '..'not in f.parts and str(f)==s,'local path')
  p=w/f;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 observed=[]
 receipt=dict(alias=alias,j=i,work=key,steps=observed,files={n:digest(b)for n,b in files.items()})
 for gpu,cmd in stages:
  arr=['taskset','-c',','.join(map(str,affinity))]
  if not gpu:arr+=['prlimit','--as='+str(48*1024**3),'--']
  arr+=['/usr/bin/python3','-I',root/'tools/isolated_compute.py','--work',w,'--papers',root/'compute/papers/replay','--timeout','1800','--','/bin/bash','--noprofile','--norc','-c',('#gpu\n' if gpu else '')+cmd]
  for attempt in range(4):
   t=time.time();r=sp.run(arr,capture_output=True,timeout=3700)
   row=dict(device=gpu,cmd=cmd,exit=r.returncode,t=t,seconds=round(time.time()-t,4),stdout=digest(r.stdout),stderr=digest(r.stderr),out=r.stdout[-1800:].decode(errors='replace'),err=r.stderr[-1200:].decode(errors='replace'))
   observed.append(row);save(log.with_suffix('.pending'),receipt)
   print(alias,i,cmd,r.returncode,row['seconds'],flush=True)
   if not r.returncode or not gpu or b'Shared accelerator busy'not in r.stderr:break
   time.sleep(40)
  if r.returncode:break
 def hashfile(path):
  h=hashlib.sha256()
  with path.open('rb')as f:
   while b:=f.read(1048576):h.update(b)
  return h.hexdigest()
 receipt['artifacts']={p.relative_to(w).as_posix():hashfile(p)for p in w.rglob('*')if stat.S_ISREG(p.lstat().st_mode)}
 receipt['finished']=not r.returncode
 save(log,receipt)
 log.with_suffix('.pending').unlink()
 return receipt
if __name__=='__main__':
 root=Path(sys.argv[1]).resolve();prepare(root)
 a=sys.argv[2];i=int(sys.argv[3]);out=Path(sys.argv[4]).resolve()
 need(run(root,a,i,out,sorted(os.sched_getaffinity(0))[:3])['finished'],'incomplete stage')
