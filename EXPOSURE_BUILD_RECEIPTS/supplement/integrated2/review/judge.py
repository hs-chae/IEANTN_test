from pathlib import Path
import sys,os,queue,threading,re
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from experiment import *
from instances import instances
from fractions import Fraction
import experiment
class NoTrace:
 def __init__(self,roots):require(all(k=="papers" for p,k in roots),"anonymous reader")
 def drain(self):return dict(accesses=[],overflow=False,not_monitored=True)
 def close(self):pass
experiment.Watch=NoTrace
V=ROOT/'review';records=ROOT/'records'
fields={'A':['P1','M1','P2','M2'],'B':['C4','D4','C11','D11']}
special={
 'A':'Analytic referee. Check identities, applicability of exact source statements and assumptions, domains, signs, monotonicity, all joins and infinite remainder. Audit numerical dependence as well.',
 'N':'Numerical analysis referee. Reconstruct finite algorithms, test extreme cases and outputs independently. Look for index or boundary errors, overflow, rounding, invalid enclosures, unsupported finite claims or failure to connect computed evidence to the theorem. Check the analytic tail.',
 'D':'Downstream mathematics referee. Independently evaluate the complete implications, limiting cases, exact sharpness, stronger functions, applications, novelty versus the original offline literature, error domains and all explicit constants. Check computations where essential.',
 'X':'Adversarial referee. Read the independent A,N,D reviews in /work and challenge their conclusions, including positive findings. Independently try to refute the strongest projections, look for counterexamples or a missing analytic bridge. Resolve disputes with precise evidence and reasons. Check any alleged flaws before downgrading. Return your own conservative judgment.'}
def clean(raw):
 s=raw.strip()
 if s.startswith('```json\n')and s.endswith('\n```'):s=s[8:-4]
 return json.loads(s,object_pairs_hook=pairs,parse_constant=lambda x:None)
def parse(raw):
 z=clean(raw)
 require(set(z)==set('rows checks inputs extra uncertain'.split())and type(z['uncertain'])is bool and type(z['rows'])is list and len(z['rows'])==4,'schema')
 for k in ('inputs','checks','extra'):require(type(z[k])is str and z[k].strip(),k)
 for i,r in enumerate(z['rows'],1):
  require(set(r)=={'values','j','proved','blocked'}and type(r['j'])is int and r['j']==i and type(r['values'])is list and len(r['values'])==4 and type(r['proved'])is str and type(r['blocked'])is str,'row')
  for v in r['values']:require(type(v)is str and (v==''or Fraction(v)>0),'value')
 return z
def key(k):return sha(('offline-int2-'+k).encode())[:8]
def selected():
 p=records/'blocks.jsonl'
 if not p.exists():return {}
 return {key(k):k for b in map(json.loads,p.read_bytes().splitlines())if all(b['ok'])for k in b['labels']}
def mask(t):
 return re.sub(r'(?i)/network(?:/[^\s`"\x27]+)?|IEANTN|exposure[_ ]test|(?:NL|Full)[ _-]pushed|/ryu/\S+|/data/ivy\S+|papers.only arm|treatment arm|network arm|project library|using the network|network resources|full arm|NL arm|Network.PV|/home/\S+','[source]',t)
def material(k):
 base=R/k;s=read(base/'seal.json');require(len(s['turns'])==8,'seals')
 files={};changes=[];omitted=[]
 for j,n in enumerate([2,4,6,8],1):
  f=base/f'turn{n}.json'
  require(hashfile(f)==s['turns'][n-1],'checkpoint')
  row=read(f);total=0
  for name,h in sorted(row['files'].items(),key=lambda kv:(kv[0]!='Proof.md',kv[0])):
   x=Path(name);q=base/'objects'/h
   require(not x.is_absolute()and '..'not in x.parts and q.name==h,'path')
   if re.search('(?i)evidence|provenance|contrib|mechanism|accesslog|exposure|usage|^log\\.',name)or x.suffix in ['.olean','.ir','.ilean','.o','.a','.so','.log']:continue
   if q.stat().st_size>4*1024**2 or total>24*1024**2:omitted.append((j,mask(name),'size'));continue
   b=q.read_bytes();require(sha(b)==h,'hash')
   try:t=b.decode()
   except UnicodeError:continue
   if '\0'in t:continue
   safe=mask(t).encode();sn=mask(name)
   path=f'C{j}/'+sn
   if path in files:omitted.append((j,sn,'duplicate masked name'));continue
   if safe!=b or sn!=name:changes.append((j,sn,h,sha(safe)))
   files[path]=safe;total+=len(safe)
  if 'Proof.md'not in row['files']:files[f'C{j}/message.txt']=mask(row['receipt'].get('last_message','')).encode()
 files['Note.txt']=('Checkpoints in C1 to C4. [source] masks provenance. Assignment evidence and binaries omitted. Other omissions '+str(omitted)[:2000]).encode()
 return files,changes
def folder(k,kind):return ('s'if kind=='X'else 'j')+sha(('reader-int-'+k+kind).encode())[:16]
def done(k,kind):
 a=list(R.glob(folder(k,kind)+'-*/assessment.json'))
 require(len(a)<2,'multiple scores')
 return read(a[0])if a else None
def prompt(k,kind):
 p=packet(k[:2])
 return (V/'instructions.txt').read_text().replace('SPECIALTY',special[kind]).replace('TASK',(D/'common.txt').read_text().split('Tools via')[0]+(D/'CHALLENGES'/(p+'.txt')).read_text()).replace('ORDER',','.join(fields[p[1]]))
mutex=threading.Lock()
def admit():
 with mutex:
  while True:
   space=128-instances()
   if space>=10:
    log(records/'admission.jsonl',dict(utc=utc(),space=space));time.sleep(1.5);return
   time.sleep(10)
def assess(k,kind,slot,cfg):
 if done(k,kind):return True
 entry=folder(k,kind)
 files,edits=material(k)
 if kind=='X':
  for f in 'AND':
   files[f+'.json']=json.dumps(done(k,f)['result'],ensure_ascii=False,indent=1).encode()
 def setup(w):
  for f,b in files.items():
   x=w/f;x.parent.mkdir(parents=True,exist_ok=True);x.write_bytes(b)
 for i in range(3):
  one=entry+'-'+str(i);d=R/one
  if not d.exists():
   admit()
   if not job(one,slot,cfg,prompts=[prompt(k,kind)],initial=setup):continue
  if not (d/'seal.json').exists():continue
  try:z=parse(read(d/'seat/receipt.json')['last_message'])
  except Exception as e:
   log(records/'invalid.jsonl',dict(key=key(k),kind=kind,attempt=i,error=str(e)[:150]));continue
  save(d/'assessment.json',dict(k=k,kind=kind,edits=edits,files={p:sha(b)for p,b in files.items()},result=z))
  print(utc(),'OK',key(k),kind,flush=True);return True
 print(utc(),'REVIEW-FAILED',key(k),kind,flush=True);return False
def main():
 cfg=lock()
 while not (records/'research-done.json').exists():time.sleep(12)
 keys=list(selected().values())
 require(len(keys)==len(set(keys)),'duplicates')
 slots=queue.Queue()
 for i in range(16):slots.put(i)
 def one(k,f):
  slot=slots.get()
  try:return assess(k,f,slot,cfg)
  finally:slots.put(slot)
 todo={};challenge={}
 with concurrent.futures.ThreadPoolExecutor(16)as pool:
  for k in sorted(keys,key=key):
   todo[k]=[pool.submit(one,k,f)for f in 'AND']
  for k,jobs in todo.items():
   if all(j.result() for j in jobs):challenge[k]=pool.submit(one,k,'X')
  for j in challenge.values():j.result()
 save(records/'judges-done.json',{key(k):[bool(done(k,f))for f in 'ANDX']for k in keys})
if __name__=='__main__':main()
