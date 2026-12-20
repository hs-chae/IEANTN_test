from freeze import *
from watch import Watch
import traceback,datetime,contextlib
def snapshot(w,out,index):
 folder=out/'objects';folder.mkdir(exist_ok=True)
 files={}
 for p in w.rglob('*'):
  st=p.lstat()
  if stat.S_ISREG(st.st_mode) and st.st_nlink==1 and (st.st_size<=8*1024**2 or p.suffix.lower() in ['.md','.lean','.txt','.py','.cpp','.sh','.c','.hpp','.csv','.json','.sage','.gp','.cc','.h','.cu']):
   h=hashfile(p);files[str(p.relative_to(w))]=h
   if not (folder/h).exists():shutil.copyfile(p,folder/h)
 save(out/f'files{index}.json',files)
 return files
def usage(w):
 sizes=[p.lstat().st_size for p in w.rglob('*') if p.is_file() and not p.is_symlink()]
 return {'bytes':sum(sizes),'count':len(sizes)}
def run(label,slot,cfg,barrier=None,prompts=None,initial=None):
 review=prompts is not None
 out=R/label;out.mkdir(parents=True,exist_ok=False)
 arm='NL' if review else label.split('-')[1]
 if not review:
  key=label.rsplit('-',1)[0];prompts=[task(key,j)for j in range(1,9)]
  require([sha(x.encode())for x in prompts]==cfg['tasks'][key],'prompts')
 k=secrets.token_hex(12)
 cpu=','.join(map(str,range(3*slot,3*slot+3)))
 require(set(map(int,cpu.split(',')))<=os.sched_getaffinity(0),'cpu')
 save(out/'entry.json',dict(slot=slot,k=k,arm=arm,utc=utc(),review=review))
 w=ROOT/'compute/work'/k;p=ROOT/'compute/papers'/k;n=ROOT/'compute/network'/k
 w.mkdir()
 if initial:initial(w)
 shutil.copytree(ROOT/'corpus/common',p);require(hashdir(p)==cfg['papers'],'papers')
 cmd=['taskset','-c',cpu,'/usr/bin/python3','-I',str(ROOT/'tools/isolated_compute.py'),'--work',str(w),'--papers',str(p)]
 trees=[(p,'papers')]
 if arm!='NL':
  shutil.copytree(n.parent/arm,n)
  require(hashdir(n)==cfg[arm],'full input')
  cmd+=['--network-input',str(n)];trees.append((n,'network'))
 (out/'broker').mkdir();(out/'cache').mkdir()
 save(out/'mounted.json',dict(books=hashdir(p),library=hashdir(n) if arm!='NL'else None,empty=not any(w.iterdir()),utc=utc()))
 watch=Watch(trees);count=0
 def callback(name,arg):
  nonlocal count,queries,calls
  count+=1;calls+=1;t=time.monotonic();queries+=int(name=='paper_request')
  item=dict(n=count,turn=j,name=name,argument=arg,at=utc(),tokens=s.receipt.get('tokens',{}).get('total',{}).get('outputTokens',0))
  watch.drain()
  if calls>(32 if review else 28) or name=='paper_request' and queries>8:
   res='Call or academic quota exhausted for this turn.';item['denied']=True
  elif name=='paper_request':
   res=handle(arg,p,out/'broker',out/'cache')
  else:
   require(name=='compute','route')
   acct=out/f'acct{count}'
   bound=[] if arg.startswith('#gpu\n')else ['prlimit','--as='+str(48*1024**3),'--']
   r=sp.run(['/usr/bin/time','-o',str(acct),'-f','%U %S %M',*bound,*cmd,'--timeout','420','--','/bin/bash','--noprofile','--norc','-c',arg],capture_output=True,timeout=3600)
   if arg.startswith('#gpu\n'):
    qfile=ROOT/'records'/('queue-'+k)
    item['queue']=float(qfile.read_text().splitlines()[-1])if qfile.exists() else None
   item.update(resource=acct.read_text().splitlines()[-1],stdout=sha(r.stdout),stderr=sha(r.stderr),code=r.returncode)
   res=json.dumps(dict(exit_code=r.returncode,stdout=r.stdout[:24000].decode(errors='replace'),stderr=r.stderr[:5000].decode(errors='replace'),truncated=len(r.stdout)>24000 or len(r.stderr)>5000))
  item.update(usage(w));item.update(watch.drain());item.update(reply=res,sha256=sha(res.encode()),seconds=time.monotonic()-t)
  log(out/'calls.jsonl',item)
  if name=='compute' and not item.get('denied') and not review:snapshot(w,out,count)
  return res
 s=None
 try:
  s=Session(out/'seat','judge' if review else 'research',callback)
  s.start()
  if barrier:barrier.wait(900)
  for j,prompt in enumerate(prompts,1):
   (out/f'prompt{j}.txt').write_text(prompt)
   calls=queries=0
   s.receipt.pop('last_message',None)
   begin=utc()
   s.turn(prompt)
   require(s.receipt.get('checks',{}).get('completed')and all(s.receipt['checks'].values())and s.receipt['cli']==cfg['cli'],'status')
   files=snapshot(w,out,f'CP{j}')
   save(out/f'all{j}.json',{str(p.relative_to(w)):hashfile(p)for p in w.rglob('*') if stat.S_ISREG(p.lstat().st_mode)and str(p.relative_to(w))not in files})
   save(out/f'turn{j}.json',dict(receipt=s.receipt,files=files,access=hashfile(out/'calls.jsonl') if count else None,total=count,queries=queries,calls=calls,begin=begin,utc=utc()))
   print(utc(),label,j,calls,queries,s.receipt.get('tokens',{}).get('total',{}).get('outputTokens'),flush=True)
 except BaseException:
  (out/'exception.txt').write_text(traceback.format_exc())
 finally:
  if s:s.close()
  watch.close()
 if (out/'exception.txt').exists():return False
 require(hashdir(p)==cfg['papers'] and (arm=='NL' or hashdir(n)==cfg['full']),'mount drift')
 save(out/'seal.json',dict(receipt=hashfile(out/'seat/receipt.json'),turns=[hashfile(out/f'turn{j}.json')for j in range(1,len(prompts)+1)],access=hashfile(out/'calls.jsonl') if count else None,calls=count,utc=utc()))
 return True
def job(*args,**kw):
 try:return run(*args,**kw)
 except Exception:
  if len(args)>3 and args[3]:args[3].abort()
  log(ROOT/'records/crashes.jsonl',dict(label=args[0],utc=utc(),error=traceback.format_exc()))
  return False
def block(b,slot,cfg):
 for i in range(3):
  labels=[v+f'-{i}' for v in b]
  if all((R/k/'seal.json').exists()for k in labels):return
  if any((R/k).exists()for k in labels):continue
  bt=threading.Barrier(2)
  with concurrent.futures.ThreadPoolExecutor(2)as ex:
   jobs=[ex.submit(job,label,slot+j,cfg,bt) for j,label in enumerate(labels)]
   ok=[f.result() for f in jobs]
  log(ROOT/'records/blocks.jsonl',dict(labels=labels,ok=ok,at=utc()))
  if all(ok):return
  time.sleep(12)
def main():
 cfg=lock()
 R.mkdir(exist_ok=True)
 with concurrent.futures.ThreadPoolExecutor(9)as ex:
  def sequence(i):
   for wave in cfg['order']:block(wave[i],2*(i%9),cfg)
  for start in (0,9):
   list(ex.map(sequence,range(start,start+9)))
 save(ROOT/'records/research-done.json',dict(utc=utc()))
if __name__=='__main__':main()
