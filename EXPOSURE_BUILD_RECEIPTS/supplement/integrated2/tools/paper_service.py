"""Trusted relay. Only a citation crosses into a fresh, scholarly-metadata process. Private receipts and content-checked deliveries."""
import hashlib,os,sys,json,secrets,re,subprocess as sp,time,datetime
from pathlib import Path
from contextlib import contextmanager
from tempfile import TemporaryDirectory
ROOT=Path(__file__).resolve().parents[1]
def sha(b):return hashlib.sha256(b).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def need(ok,why):
 if not ok:raise ValueError(why)
def log(path,row):
 data=(json.dumps(row,sort_keys=True,ensure_ascii=True)+'\n').encode()
 fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_APPEND,0o600)
 try:
  if os.write(fd,data)!=len(data):raise OSError('short event')
  os.fsync(fd)
 finally:os.close(fd)
def handle(q,papers,queue,bank):
 v={'status':'invalid','scope':'local corpus only'}
 if type(q)is str and 1<=len(q.strip())<=700 and not re.search(r'://|\.\.|\x00',q):
  entries=json.loads((papers/'catalogue.json').read_bytes())['files']
  tag=q.lower().strip().removeprefix('paper:').strip()
  z=[e for e in entries if len(tag)>=6 and tag in e['name'].lower()]
  if len(z)==1:
   e=z[0];need(sha((papers/e['name']).read_bytes())==e['sha256'],'paper')
   v.update(status='delivered',paper=e,location='/papers/'+e['name'])
  else:
   result=sp.run(['/usr/bin/unshare','--user','--map-root-user','--net','--',sys.executable,'-IB','tools/semantic.py','query'],cwd=ROOT,input=q,text=True,capture_output=True,timeout=60,env=dict(LANG='C.UTF-8',TOKENIZERS_PARALLELISM='false',OPENBLAS_NUM_THREADS='1'))
   need(result.returncode==0,'index query');v.update(status='search',entries=json.loads(result.stdout))
 data=json.dumps(v,ensure_ascii=False)
 log(queue/'events.jsonl',dict(query=q,sha256=sha(data.encode()),status=v['status'],at=now()))
 return data
