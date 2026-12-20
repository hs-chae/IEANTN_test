from pathlib import Path
import sys,os,re,queue,random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from experiment import *
from fractions import Fraction
# Referees get no exposure treatment. Skip their per-directory read counters
# so that they do not compete with the mandatory research instrumentation.
class ReviewLog:
 def __init__(self,roots):require(all(k=="papers" for p,k in roots),"review-only")
 def drain(self):return dict(accesses=[],overflow=False,not_monitored=True)
 def close(self):pass
import experiment
experiment.Watch=ReviewLog
V=ROOT/'review'
def prompt(k,kind):
 a=(V/'main.txt').read_text().replace('SUBJECT',kind).replace('FIELDS',(V/(kind+'.txt')).read_text())
 return a.replace('TASK',(D/k[0]).read_text()+'\n'+(D/'common.txt').read_text().split('Tools via')[0])
def clean(raw):
 v=raw.strip()
 if v.startswith('```json\n')and v.endswith('\n```'):v=v[8:-4]
 return json.loads(v,object_pairs_hook=pairs)
def parse(raw,kind):
 z=clean(raw)
 require(set(z)==set('rows checks inputs extensions uncertain'.split()) and type(z['uncertain']) is bool and len(z['rows'])==4,'format')
 for x in ['checks','inputs','extensions']:require(isinstance(z[x],str) and z[x].strip(),'details')
 for i,t in enumerate(z['rows'],1):
  require(set(t)==set(('j ray quant first unit triples frontier blocked'+(' half b100 b400 b4000' if kind=='A'else '')).split())and t['j']==i and all(type(t[f]) is bool for f in ['ray','quant']) and all(type(t[f]) is str for f in ['first','unit','frontier','blocked']) and type(t['triples'])is list,'row')
  require(t['ray'] or not t['quant'],'quant')
  if kind=='L':
   require(not t['unit']and t['quant']==t['ray'],'L')
   for n,c,r in t['triples']:require(type(n)is int and type(r)is int and n>0 and r>0 and type(c)is str and Fraction(c)>0,'triple')
  elif kind=='A':
   require(t['first']==t['half'] and not t['unit'] and t['ray']==t['quant'],'A')
   for w in ['b100','b400','b4000']:require(type(t[w])is str and (not t[w] or Fraction(t[w].removeprefix('open:'))>0),'b')
   for n,c,r in t['triples']:require(type(n)is int and n>0 and r==1 and type(c)is str and Fraction(c)>0,'count triple')
  else:require(not t['triples'],'R')
 return z
def material(k):
 base=R/k;s=read(base/'seal.json');require(len(s['turns'])==4,'CP')
 out={};withheld=[];edits=[]
 for j,h in enumerate(s['turns'],1):
  p=base/f'turn{j}.json'
  require(hashfile(p)==h,'checkpoint')
  metadata=read(p)
  for name,digest in metadata['files'].items():
   f=Path(name)
   require(not f.is_absolute() and '..' not in f.parts,'relative')
   if f.name.lower() in ['evidence.md','evidence.txt','log.md'] or f.suffix in ['.olean','.ir','.ilean','.o','.a','.so']:continue
   file=base/'objects'/digest
   if file.stat().st_size>3*1024**2:
    withheld.append((j,name,'size')); continue
   data=file.read_bytes()
   require(sha(data)==digest,'source')
   try:t=data.decode()
   except UnicodeError:continue
   if '\x00'in t:continue
   if re.search(r'(?i)/network/|IEANTN|exposure[_ ]test|NL.pushed|Full.pushed|/ryu/|/data/ivy|papers.only arm|treatment arm|network arm|project library|using the network|network resources',t):
    edited=re.sub(r'(?i)/network/[^\s`]+|IEANTN|exposure[_ ]test|NL.pushed|Full.pushed|/ryu/\S+|/data/ivy\S+|papers.only arm|treatment arm|network arm|project library|using the network|network resources','[source]',t)
    edits.append((j,name,digest,sha(edited.encode())));data=edited.encode()
   out['C'+str(j)+'/'+name]=data
  if 'Proof.md' not in metadata['files']:out[f'C{j}/message.txt']=metadata['receipt'].get('last_message','').encode()
 note='Anonymous checkpoints. Evidence notes and compiled binaries omitted. [source] means a masked provenance string. Other omissions '+str(withheld)
 out['Note.txt']=note.encode()
 return out,edits
def assess(k,kind,slot,cfg):
 entry=sha(('reader-blue1-'+k+kind).encode())[:14]
 files,edits=material(k)
 def prep(w):
  for f,b in files.items():
   p=w/f;p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(b)
 for j in range(3):
  name='j'+entry+'-'+str(j);a=R/name
  if not a.exists():
   if not job(name,slot,cfg,prompts=[prompt(k,kind)],initial=prep):continue
  if not (a/'seal.json').exists():continue
  if (a/'assessment.json').exists():return
  try:z=parse(read(a/'seat/receipt.json')['last_message'],kind)
  except Exception as e:
   log(ROOT/'records/invalid.jsonl',dict(k=k,kind=kind,attempt=j,error=str(e)[:180]));continue
  save(a/'assessment.json',dict(k=k,kind=kind,edits=edits,files={p:sha(b) for p,b in files.items()},result=z))
  print(utc(),'OK',entry,kind,flush=True);return
 print(utc(),'REVIEW-FAILED',entry,flush=True)
def main():
 cfg=lock(); todo={};slots=queue.Queue()
 for s in range(18,26):slots.put(s)
 def take(k,kind):
  s=slots.get()
  try:assess(k,kind,s,cfg)
  finally:slots.put(s)
 with concurrent.futures.ThreadPoolExecutor(8)as ex:
  while True:
   if (ROOT/'records/blocks.jsonl').is_file():
    for b in map(json.loads,(ROOT/'records/blocks.jsonl').read_bytes().splitlines()):
     if not all(b['ok']):continue
     keys=[(u,t) for u in b['labels'] for t in 'LRA']
     for key in sorted(keys,key=lambda key:sha(str(key).encode())):
      if key not in todo:todo[key]=ex.submit(take,*key)
   for f in todo.values():
    if f.done():f.result()
   if (ROOT/'records/research-done.json').is_file()and all(f.done()for f in todo.values()):break
   time.sleep(6)
 save(ROOT/'records/judges-done.json',dict(n=len(todo),at=utc()))
if __name__=='__main__':main()
