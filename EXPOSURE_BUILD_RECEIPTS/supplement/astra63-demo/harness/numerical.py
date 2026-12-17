from collect import *
import concurrent.futures
base=ROOT/'receipts/numbers';base.mkdir(exist_ok=True)
def check(key):
 p=R/key;seal=read(p/'seal.json')
 files=seal['files'];d=base/key;d.mkdir()
 results=[]
 for i,(name,h) in enumerate(sorted(files.items())):
  if '/' in name or not name.endswith('.py'):continue
  require(re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_.-]*',name),'script')
  w='number'+secrets.token_hex(11);path=ROOT/'compute/work'/w;path.mkdir()
  for f,v in files.items():
   if '/'in f or not f.endswith(('.md','.py','.json','.txt','.csv')):continue
   require(hashfile(p/'objects'/v)==v,'drift')
   shutil.copyfile(p/'objects'/v,path/f)
  entry=read(p/'entry.json');cmd=['taskset','-c','112-115','/usr/bin/python3','-I',ROOT/'tools/isolated_compute.py','--work',path,'--papers',ROOT/'compute/papers'/entry['k'],'--timeout','240','--','/usr/bin/python3','-IB',name]
  t=time.monotonic();r=sp.run(cmd,capture_output=True)
  out=r.stdout+r.stderr
  (d/(name+'.log')).write_bytes(out)
  print(key,name,r.returncode,len(out),flush=True)
  results.append(dict(name=name,source=h,code=r.returncode,seconds=round(time.monotonic()-t,4),output=sha(out),bytes=len(out),uses_assert=bool(re.search(rb'\bassert\b',(p/'objects'/h).read_bytes()))))
 save(d/'result.json',results)
with concurrent.futures.ThreadPoolExecutor(3)as ex:
 work={}
 while True:
  for f in sorted(R.glob('*/seal.json')):
   k=f.parent.name
   if k.startswith('j') or (base/k).exists() or k in work:continue
   work[k]=ex.submit(check,k)
  for j in work.values():
   if j.done():j.result()
  if (ROOT/'records/research-done.json').exists()and all(i.done()for i in work.values()):break
  time.sleep(10)
