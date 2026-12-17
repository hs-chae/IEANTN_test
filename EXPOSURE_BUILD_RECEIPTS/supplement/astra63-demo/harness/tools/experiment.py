from freeze import *
from watch import Watch
import traceback
D=ROOT/'design';R=ROOT/'private/runs'
def snapshot(w,out,n):
 copies=out/'objects';copies.mkdir(exist_ok=True)
 result={}
 for p in w.rglob('*'):
  st=p.lstat()
  if stat.S_ISREG(st.st_mode) and st.st_nlink==1 and st.st_size<=2000000 and p.suffix.lower() in ['.md','.lean','.txt','.py','.cpp','.sh','.c','.hpp','.csv','.json','.sage','.gp','.cc','.h','.cu']:
   h=hashfile(p);result[str(p.relative_to(w))]=h
   if not (copies/h).exists():shutil.copyfile(p,copies/h)
 save(out/f'files{n}.json',result)
 return result
def lock():
 c=read(ROOT/'public/freeze.json')
 pin=(ROOT/'control/pin').read_text().strip()
 require(len(pin)==40 and pin.isalnum(),'pin')
 z=sp.check_output(['git','-C',ROOT/'publication','show',pin+':EXPOSURE_BUILD_RECEIPTS/supplement/astra63-demo/freeze.json'])
 require(sha(z)==hashfile(ROOT/'public/freeze.json'),'different freeze')
 for k,v in c['frozen_files'].items():require(hashfile(ROOT/k)==v,k)
 return c
def run(label,slot,cfg,prompt=None,proof=None):
 review=prompt is not None
 out=R/label;out.mkdir(parents=True,exist_ok=False)
 arm='NL' if review else label.split('-')[3]
 if not review:
  key='-'.join(label.split('-')[:4]);prompt=task(key);require(sha(prompt.encode())==cfg['tasks'][key],'task')
 (out/'task.txt').write_text(prompt)
 k=secrets.token_hex(12)
 cpu=','.join(map(str,range(4*slot,4*slot+4)))
 require(set(map(int,cpu.split(',')))<=os.sched_getaffinity(0),'cpu')
 save(out/'entry.json',dict(slot=slot,k=k,arm=arm,utc=utc(),review=review))
 w=ROOT/'compute/work'/k;p=ROOT/'compute/papers'/k;n=ROOT/'compute/network'/k
 w.mkdir()
 if proof is not None:(w/'Proof.md').write_bytes(proof)
 shutil.copytree(ROOT/'corpus/common',p);require(hashdir(p)==cfg['papers'],'common')
 cmd=['taskset','-c',cpu,'/usr/bin/python3','-I',str(ROOT/'tools/isolated_compute.py'),'--work',str(w),'--papers',str(p)]
 trees=[(p,'papers')]
 if arm!='NL':
  shutil.copytree(n.parent/arm,n)
  require(hashdir(n)==cfg['inputs'][arm],'view')
  cmd+=['--network-input',str(n)];trees.append((n,'network'))
 (out/'broker').mkdir();(out/'cache').mkdir()
 watch=Watch(trees);count=0;limit=10 if review else 24
 def callback(name,arg):
  nonlocal count
  count+=1;t=time.monotonic()
  item=dict(n=count,name=name,argument=arg,at=utc(),tokens=s.receipt.get('tokens',{}).get('total',{}).get('outputTokens',0))
  skip=watch.drain()
  if count>limit:res='Tool budget exhausted. Give your final result now.';item['denied']=True
  elif name=='paper_request':
   res=handle(arg,p,out/'broker',out/'cache')
  else:
   require(name=='compute','route')
   acct=out/f'acct{count}'
   r=sp.run(['/usr/bin/time','-o',str(acct),'-f','%U %S %M',*cmd,'--timeout','1800','--','/bin/bash','--noprofile','--norc','-c',arg],capture_output=True,timeout=1840)
   item.update(resource=acct.read_text().splitlines()[-1],stdout=sha(r.stdout),stderr=sha(r.stderr),code=r.returncode)
   res=json.dumps(dict(exit_code=r.returncode,stdout=r.stdout[:24000].decode(errors='replace'),stderr=r.stderr[:5000].decode(errors='replace'),truncated=len(r.stdout)>24000 or len(r.stderr)>5000))
  item.update(watch.drain())
  item.update(reply=res,seconds=time.monotonic()-t)
  if name=='compute' and count<=limit:snapshot(w,out,count)
  log(out/'calls.jsonl',item)
  return res
 s=None
 try:
  s=Session(out/'seat','judge' if review else 'research',callback)
  s.start();s.turn(prompt)
  require(s.receipt.get('checks',{}).get('completed'),'turn failed')
 except BaseException:
  (out/'exception.txt').write_text(traceback.format_exc())
 finally:
  if s:s.close()
  watch.close()
  files=snapshot(w,out,'Final')
  if not (out/'exception.txt').exists():
   require(all(s.receipt['checks'].values()) and s.receipt['cli']==cfg['cli'],'status')
   save(out/'seal.json',dict(receipt=hashfile(out/'seat/receipt.json'),files=files,access=hashfile(out/'calls.jsonl') if count else None,calls=count,utc=utc(),proof=sha(proof) if review else None))
   return True
 return False
def job(*args):
 try:return run(*args)
 except Exception:
  log(ROOT/'records/crashes.jsonl',dict(label=args[0],utc=utc(),error=traceback.format_exc()))
  return False
def block(b,slot,cfg):
 for i in range(3):
  labels=[v+f'-{i}' for v in b]
  with concurrent.futures.ThreadPoolExecutor(len(b))as ex:
   jobs=[ex.submit(job,label,slot+j,cfg) for j,label in enumerate(labels)]
   ok=[f.result() for f in jobs]
  print(utc(),labels,ok,flush=True)
  log(ROOT/'records/blocks.jsonl',dict(labels=labels,ok=ok,at=utc()))
  if all(ok):return
  time.sleep(8)
def main():
 cfg=lock()
 require(cfg==require_controls(),'frozen')
 R.mkdir()
 for wave in queue():
  with concurrent.futures.ThreadPoolExecutor(4)as ex:
   def sequence(index):
    for b in wave[index::4]:block(b,4*index,cfg)
   list(ex.map(sequence,range(4)))
 save(ROOT/'records/research-done.json',dict(utc=utc()))
if __name__=='__main__':main()
