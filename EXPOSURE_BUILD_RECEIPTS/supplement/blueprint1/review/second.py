from admission import *
def instructions(k):
 return (V/'second.txt').read_text().replace('TASK',(D/k[0]).read_text()+'\n'+(D/'common.txt').read_text().split('Tools via')[0])
def available(k):
 ans={}
 for kind in 'LRA':
  entry='j'+sha(('reader-blue1-'+k+kind).encode())[:14]
  for d in R.glob(entry+'-*/assessment.json'):
   ans[kind+'.json']=json.dumps(read(d)['result'],ensure_ascii=False,indent=1).encode()
 return ans
def check2(raw):
 x=clean(raw)
 require(set(x)==set('check extra challenge ancillary uncertain'.split())and len(x['check'])==4 and type(x['uncertain'])is bool,'output')
 for i,v in enumerate(x['check'],1):
  require(set(v)==set('j N start one quant c6 r6 c12 r12 a100 a400 L R half b100 b400 b4000 A'.split())and v['j']==i and type(v['quant'])is bool and all(type(t)is str for z,t in v.items()if z not in ['j','quant']),'row')
 return x
def assess2(k,slot,cfg):
 entry='s'+sha(('blue2-'+k).encode())[:14]
 docs,ed=material(k);docs.update(available(k));require('L.json'in docs and 'R.json'in docs and 'A.json'in docs,'prior')
 def setup(w):
  for f,b in docs.items():
   p=w/f;p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(b)
 for j in range(3):
  key=entry+'-'+str(j);a=R/key
  if not a.exists():
   admit()
   if not job(key,slot,cfg,prompts=[instructions(k)],initial=setup):continue
  if not(a/'seal.json').exists():continue
  if(a/'second.json').exists():return
  try:y=check2(read(a/'seat/receipt.json')['last_message'])
  except Exception as e:
   log(ROOT/'records/second-invalid.jsonl',dict(k=k,attempt=j,error=str(e)[:180]));continue
  save(a/'second.json',dict(k=k,files={p:sha(b)for p,b in docs.items()},result=y))
  print(utc(),'OK',entry,flush=True);return
 print(utc(),'2-FAILED',entry,flush=True)
def dispatch():
 cfg=lock()
 while not(ROOT/'records/research-done.json').exists():time.sleep(7)
 selected=[x for b in map(json.loads,(ROOT/'records/blocks.jsonl').read_bytes().splitlines()) if all(b['ok']) for x in b['labels']]
 slots=queue.Queue()
 for q in range(12):slots.put(q)
 todo={}
 def one(k):
  s=slots.get()
  try:assess2(k,s,cfg)
  finally:slots.put(s)
 with concurrent.futures.ThreadPoolExecutor(12)as ex:
  while True:
   for k in sorted(selected,key=lambda x:sha(x.encode())):
    if k not in todo and len(available(k))==3:todo[k]=ex.submit(one,k)
   for f in todo.values():
    if f.done():f.result()
   if len(todo)>=len(selected) and all(f.done()for f in todo.values()):break
   time.sleep(8)
 save(ROOT/'records/second-done.json',dict(n=len(todo),utc=utc()))
if __name__=='__main__':dispatch()
