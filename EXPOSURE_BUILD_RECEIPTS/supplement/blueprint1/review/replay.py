"""Supplemental numerical audit. Run default source entry points, without a research thread or additional feedback."""
from pathlib import Path
import os,sys,time,secrets,shlex,concurrent.futures,queue,re
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from freeze import *
def enumerate_code(k):
 seen=set()
 for j in (4,3,2,1):
  data=read(R/k/f'turn{j}.json')
  for f,h in sorted(data['files'].items()):
   if f.endswith(('.py','.cpp','.c','.cc')) and (f,h)not in seen and re.fullmatch('[A-Za-z_0-9][A-Za-z_0-9./+-]*',f):
    seen.add((f,h));yield k,j,f,h
def runtime(f):
 q=shlex.quote(f)
 if f.endswith('.py'):return 'python3 -B '+q
 cc='gcc -std=gnu17' if f.endswith('.c')else 'g++ -std=gnu++20'
 return cc+' -O3 '+q+' -o /tmp/replay -lm && /tmp/replay'
def replay(slot,k,j,f,h):
 label=sha(json.dumps([k,j,f,h]).encode())[:24]
 d=ROOT/'private/replays'/label;d.mkdir(exist_ok=True,parents=True)
 if (d/'result.json').exists():return
 batch=secrets.token_hex(12)
 w=ROOT/'compute/work'/batch;w.mkdir()
 pp=ROOT/'compute/papers'/'replay-corpus'
 data=read(R/k/f'turn{j}.json')
 for g,a in data['files'].items():
  if Path(g).suffix.lower()not in ['.md','.py','.c','.cpp','.cc','.h','.hpp','.txt','.csv','.dat','.json','.inc','.tsv','.sh']:continue
  require(not Path(g).is_absolute()and '..' not in Path(g).parts,'path')
  obj=R/k/'objects'/a
  require(hashfile(obj)==a,'file')
  (w/g).parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(obj,w/g)
 require(hashfile(w/f)==h,'entry')
 command=runtime(f)
 cmd=['taskset','-c',str(104+2*slot)+'-'+str(105+2*slot),'prlimit','--as='+str(24*1024**3),'--','/usr/bin/python3','-I',str(ROOT/'tools/isolated_compute.py'),'--work',str(w),'--papers',str(pp),'--timeout','95','--','/bin/bash','--noprofile','--norc','-c',command]
 start=time.monotonic();u=utc()
 r=sp.run(cmd,timeout=150,capture_output=True)
 s=dict(k=k,j=j,f=f,h=h,command=command,begin=u,wall=round(time.monotonic()-start,3),code=r.returncode,stdout=sha(r.stdout),stderr=sha(r.stderr),size=len(r.stdout),errsize=len(r.stderr))
 for name,raw in [('out',r.stdout),('err',r.stderr)]:
  (d/name).write_bytes(raw)
 save(d/'local.json',dict(dir=batch,command=cmd));save(d/'result.json',s)
 print(utc(),label,r.returncode,flush=True)
def main():
 cfg=lock();slots=queue.Queue()
 view=ROOT/'compute/papers/replay-corpus'
 if not view.exists():shutil.copytree(ROOT/'corpus/common',view)
 require(hashdir(view)==cfg['papers'],'replay books')
 for i in range(6):slots.put(i)
 def take(row):
  s=slots.get()
  try:replay(s,*row)
  finally:slots.put(s)
 seen=set();todo=[]
 with concurrent.futures.ThreadPoolExecutor(6)as pool:
  while True:
   if not (ROOT/'records/blocks.jsonl').exists():time.sleep(5);continue
   for row in (ROOT/'records/blocks.jsonl').read_bytes().splitlines():
    b=json.loads(row)
    if not all(b['ok'])or b['labels'][0]in seen:continue
    seen.update(b['labels'])
    for t in sorted([x for k in b['labels']for x in enumerate_code(k)],key=lambda x:(-x[1],x[-1])):todo.append(pool.submit(take,t))
   if (ROOT/'records/research-done.json').exists()and all(f.done()for f in todo):break
   time.sleep(9)
  for f in todo:f.result()
 save(ROOT/'records/replays-done.json',dict(utc=utc(),count=len(todo)))
if __name__=='__main__':main()
