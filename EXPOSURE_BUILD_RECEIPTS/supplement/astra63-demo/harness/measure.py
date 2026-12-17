from collect import *
import concurrent.futures
base=ROOT/'receipts/metered';base.mkdir(exist_ok=True)
def check(key):
 p=R/key;seal=read(p/'seal.json')
 files=seal['files'];d=base/key;d.mkdir()
 results=[]
 for i,(name,h) in enumerate(sorted(files.items())):
  if '/' in name or not name.endswith(('.lean','.py')):continue
  require(re.fullmatch(r'[\w][\w.+-]*',name),'script')
  w='measure'+secrets.token_hex(11);path=ROOT/'compute/work'/w;path.mkdir()
  for f,v in files.items():
   if '/'in f or not f.endswith(('.md','.py','.json','.txt','.csv','.lean')):continue
   require(hashfile(p/'objects'/v)==v,'drift')
   shutil.copyfile(p/'objects'/v,path/f)
  shutil.copyfile(pub/'repro/meter.py',path/'__meter.py')
  args=['lean','-j2','-o','/work/out.olean','--',name] if name.endswith('.lean') else ['python3','-IB',name]
  entry=read(p/'entry.json');cmd=['taskset','-c','116-123','/usr/bin/python3','-I',ROOT/'tools/isolated_compute.py','--work',path,'--papers',ROOT/'compute/papers'/entry['k'],'--timeout','1200','--','/usr/bin/python3','-IB','__meter.py',*args]
  r=sp.run(cmd,capture_output=True)
  out=r.stdout;(d/(name+'.log')).write_bytes(out)
  if not r.returncode:
   v=json.loads(r.stderr);require(v['log']==sha(out),'log')
  else:v=dict(rc=r.returncode,reason='runner timeout or failure',stderr=r.stderr.decode()[-300:])
  print(key,name,v.get('rc'),v.get('cpu'),v.get('rssKiB'),flush=True)
  results.append(dict(name=name,source=h,**v))
 save(d/'result.json',results)
with concurrent.futures.ThreadPoolExecutor(4)as ex:
 work={}
 while True:
  for f in sorted(R.glob('*/seal.json')):
   k=f.parent.name
   if k.startswith('j') or (base/k).exists() or k in work:continue
   work[k]=ex.submit(check,k)
  for j in work.values():
   if j.done():j.result()
  if (ROOT/'records/research-done.json').exists()and all(i.done()for i in work.values()):break
  time.sleep(12)
