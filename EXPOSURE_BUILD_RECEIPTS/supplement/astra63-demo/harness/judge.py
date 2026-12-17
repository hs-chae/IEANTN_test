import sys,os
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'tools'))
from experiment import *
def verdict(v):
 if v.startswith('```json\n') and v.endswith('\n```'):v=v[8:-4]
 x=json.loads(v,object_pairs_hook=pairs)
 require(type(x)is dict and set(x)==set('valid_positive target extra bound check issues assumptions'.split()),'fields')
 for k in x:
  if k in ('valid_positive','target'):require(type(x[k])is bool,'bool')
  else:require(type(x[k])is str and x[k].strip(),'text')
 require(x['extra'] in ['supported','none','partial','invalid'] and (not x['target'] or x['valid_positive']),'scope')
 return x
def judge(k,i,slot,cfg):
 seal=read(R/k/'seal.json')
 if 'Proof.md' not in seal['files']:
  log(ROOT/'records/missing.jsonl',dict(k=k,i=i));return
 proof=(R/k/'objects'/seal['files']['Proof.md']).read_bytes()
 require(sha(proof)==seal['files']['Proof.md'],'identity')
 base=task('-'.join(k.split('-')[:4])).split('The two tools')[0]
 prompt=(D/'review.txt').read_text()+'\n\nAssignment received by the author\n'+base
 for j in range(3):
  label='j'+str(i)+'-'+k+'-'+str(j)
  if not (R/label).exists():
   if not job(label,slot,cfg,prompt,proof):continue
  if not (R/label/'seal.json').is_file():continue
  try:
   r=read(R/label/'seat/receipt.json')
   x=verdict(r['last_message'].strip())
  except Exception as ex:
   log(ROOT/'records/badreviews.jsonl',dict(label=label,error=str(ex)[:160]))
   continue
  require(read(R/label/'seal.json')['proof']==sha(proof),'seal')
  save(R/label/'assessment.json',x)
  print(utc(),label,'OK',flush=True);return
 print(utc(),k,i,'FAILED',flush=True)
def main():
 import queue as Q
 slots=Q.Queue()
 for x in range(16,20):slots.put(x)
 cfg=lock()
 def process(k,i):
  slot=slots.get()
  try:judge(k,i,slot,cfg)
  finally:slots.put(slot)
 work={}
 with concurrent.futures.ThreadPoolExecutor(4)as ex:
  while True:
   for p in sorted(R.glob('*/seal.json')):
    k=p.parent.name
    if k.startswith('j'):continue
    for i in [1,2]:
     if (k,i) not in work and not any(R.glob(f"j{i}-{k}-*/assessment.json")):work[k,i]=ex.submit(process,k,i)
   for f in work.values():
    if f.done():f.result()
   if (ROOT/'records/research-done.json').is_file()and all(f.done()for f in work.values()):break
   time.sleep(8)
 save(ROOT/'records/judges-done.json',dict(n=len(work),utc=utc()))
if __name__=='__main__':main()
