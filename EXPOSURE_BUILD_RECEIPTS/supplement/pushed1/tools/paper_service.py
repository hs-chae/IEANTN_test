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
def isolated(q,out):
 args=['/usr/bin/unshare','--user','--map-root-user','--',str(ROOT/'tools/bwrap'),'--die-with-parent','--new-session','--unshare-pid','--unshare-ipc','--unshare-uts','--hostname','paper-broker','--unshare-user','--disable-userns','--cap-drop','ALL','--clearenv','--setenv','PATH','/py/bin','--setenv','LANG','C.UTF-8','--setenv','SSL_CERT_FILE','/etc/ssl/certs/ca-certificates.crt','--setenv','OPENBLAS_NUM_THREADS','1','--setenv','TOKENIZERS_PARALLELISM','false','--proc','/proc','--remount-ro','/proc','--dev','/dev','--tmpfs','/tmp']
 for src in ['/usr/lib','/usr/lib64','/etc/nsswitch.conf','/etc/resolv.conf','/etc/ssl/certs/ca-certificates.crt']:
  args+=['--ro-bind',str(Path(src).resolve()),src]
 for src,dst in [(sys.base_prefix,'/py'),(ROOT/'tools/scholar','/service'),(ROOT/'control/model','/model')]:
  args+=['--ro-bind',str(src),dst]
 for name in ['fitz','pymupdf','onnxruntime','tokenizers','numpy','numpy.libs','packaging','typing_extensions.py','flatbuffers']:
  src=Path(sys.prefix)/'lib/python3.11/site-packages'/name
  if src.exists():args+=['--ro-bind',str(src),'/deps/'+name]
 args+=['--symlink','usr/lib','/lib','--symlink','usr/lib64','/lib64','--bind',str(out),'/out','--chdir','/service','--','/py/bin/python3.11','-IB','-OO','-c','import sys,runpy;sys.path[:0]=["/deps","/service"];runpy.run_path("/service/service.py",run_name="__main__")']
 r=sp.run(args,input=q.encode(),capture_output=True,timeout=105,close_fds=True)
 if r.returncode:raise RuntimeError(r.stderr[-650:])
 return json.loads(r.stdout),json.loads((out/'audit.json').read_bytes())
def write_checked(path,data):
 if not path.exists():
  tmp=path.with_suffix('.'+secrets.token_hex(12)+'.partial')
  with tmp.open('xb')as w:w.write(data)
  tmp.replace(path)
 need(path.is_file()and not path.is_symlink()and sha(path.read_bytes())==sha(data),'content conflict')
sys.path.insert(0,str(ROOT/"tools/scholar"))
from filtering import reason,filtered
def handle(q,papers,queue,bank):
 uid=secrets.token_hex(12);start=now();q=q.strip()
 if reason(q) or not(0<len(q)<=512 and all(c.isprintable()for c in q))or re.search(r'://|www\.|@|/home/|/work/|/network/|/proc/|file:|[.]git\b',q,re.I)or q=='_probe_':
  log(queue/'events.jsonl',dict(at=start,query_digest=sha(q.encode()),status='invalid'))
  return json.dumps({'status':'invalid','format':'academic query, DOI, OpenAlex W ID or arXiv ID only'})
 question=dict(query=q,kind='academic',request_id=uid)
 log(queue/'events.jsonl',dict(started=start,request=question))
 audit=[]
 try:
  k=re.sub('^(paper: *|arxiv: *)','',q,flags=re.I)
  cat=json.loads((papers/'catalogue.json').read_bytes())['files']
  row=next((v for v in cat if v['name']==k or v['url'].endswith('/'+k)),None)
  if row:
   path=papers/row['name']
   need(sha(path.read_bytes())==row['sha256'] and sha(path.with_suffix('.txt').read_bytes())==row['text_sha256'],'corpus drift')
   result=dict(status='delivered',paper=row,path='/papers/'+row['name'])
  else:
   with TemporaryDirectory(dir=ROOT/'scratch')as tmp:
    out=Path(tmp)
    result,audit=isolated(q,out)
    result=filtered(result)
    if result.get('status')=='delivered':
     meta=result['paper'];tag='paper-'+meta['sha256']
     need(re.fullmatch('paper-[a-f0-9]{64}',tag),'hash')
     for ext,key in [('.pdf','sha256'),('.txt','text_sha256')]:
      data=(out/('article'+ext)).read_bytes()
      need(sha(data)==meta[key],'digest')
      write_checked(papers/(tag+ext),data)
     result['path']='/papers/'+tag+'.pdf'
    elif result['status']=='results' and not re.match('^(semantic|search|theorem|keywords):',q,re.I):
     result['status']='matching_papers'
    elif result['status'] not in ('results','references','citations','related','metadata'):raise LookupError('paper pending')
 except Exception as exc:
  result=dict(status='unavailable or withheld',request_id=uid,reason=type(exc).__name__)
  with (queue/(uid+'.pending.json')).open('x')as f:json.dump(question,f)
 text=json.dumps(result,ensure_ascii=False,sort_keys=True)
 log(queue/'events.jsonl',dict(completed=now(),request_id=uid,verified_reply_sha256=sha(text.encode()),result=result,accounts=audit))
 return text
