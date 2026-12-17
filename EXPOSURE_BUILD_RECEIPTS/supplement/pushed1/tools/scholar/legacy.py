"""Trusted broker. Receives a citation and an opaque delivery directory, no model or trial history."""
from pathlib import Path
import datetime,hashlib,urllib.parse,urllib.request,re,sys,json,os,tempfile,shutil
import fitz
def sha(b):return hashlib.sha256(b).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def need(ok,n):
 if not ok:raise ValueError(n)
def log(path,row):
 line=(json.dumps(row,sort_keys=True,ensure_ascii=True)+'\n').encode()
 fd=os.open(path,os.O_APPEND|os.O_CREAT|os.O_WRONLY,0o600)
 try:
  if os.write(fd,line)!=len(line):raise OSError('short event')
  os.fsync(fd)
 finally:os.close(fd)
def plain(v):return ' '.join(re.sub(r'<[^>]*>','',str(v)).split())[:355]
def public(url,domain,limit):
 class Redirect(urllib.request.HTTPRedirectHandler):
  def redirect_request(self,req,fp,code,msg,headers,newurl):
   from filtering import verify
   verify(newurl);p=urllib.parse.urlsplit(newurl)
   need(p.scheme=='https' and p.netloc==domain,'off-origin')
   return super().redirect_request(req,fp,code,msg,headers,newurl)
 need(urllib.parse.urlsplit(url).netloc==domain,'unexpected origin')
 with urllib.request.build_opener(Redirect).open(urllib.request.Request(url,headers={'User-Agent':'BibliographyResearch/1.0'}),timeout=25) as f:
  b=f.read(limit+1);need(len(b)<=limit,'manual delivery for large PDF');return b
def search(q):
 # One metadata-only request. Never relay abstracts, snippets, full links, arbitrary URLs or terms from other calls.
 key=q.strip()
 if re.fullmatch(r'10\.\d{4,9}/\S+',key):
  url='https://api.crossref.org/works/'+urllib.parse.quote(key,safe='')
  works=[json.loads(public(url,'api.crossref.org',2000000))['message']]
 else:
  url='https://api.crossref.org/works?'+urllib.parse.urlencode({'query.bibliographic':key,'rows':12,'select':'title,author,DOI,type,published'})
  works=json.loads(public(url,'api.crossref.org',2000000))['message']['items']
 output=[]
 for x in works:
  if x.get('type') not in ['journal-article','posted-content','proceedings-article','book-chapter']:continue
  if not x.get('title') or not x.get('DOI'):continue
  output.append(dict(title=plain(x['title'][0]),authors=[plain(p.get('given','')+' '+p.get('family','')) for p in x.get('author',[])],doi=plain(x['DOI']),date=x.get('published',{}).get('date-parts')))
 return output[:6]
def fetch(aid,bank):
 name=aid+'.pdf';url='https://arxiv.org/pdf/'+aid
 raw=bank/name
 if raw.exists():pdf=raw.read_bytes()
 else:pdf=public(url,'arxiv.org',64*1024*1024)
 need(pdf.startswith(b'%PDF-'),'not a PDF')
 with fitz.open(stream=pdf,filetype='pdf') as f:
  need(len(f)>0 and not f.needs_pass and not f.embfile_count(),'manual paper review')
  stamp=re.search(r'arXiv:\s*(\d{4}\.\d{4,5}v\d+)',f[0].get_text())
  need(stamp and (stamp[1]==aid if 'v'in aid else stamp[1].split('v')[0]==aid),'version not authenticated')
  key=stamp[1]
  txt='\n\f\n'.join(page.get_text()for page in f).encode()
  title=plain(f.metadata.get('title',''));author=plain(f.metadata.get('author',''))
 if not raw.exists():
  with raw.open('xb') as h:h.write(pdf)
 return dict(version=key,url='https://arxiv.org/pdf/'+key,sha256=sha(pdf),text_sha256=sha(txt),title=title or None,authors=author or None),pdf,txt
def handle(q,papers,queue,bank):
 t=now();uid=os.urandom(12).hex();q=q.strip()
 if not (0<len(q)<=512 and not any(ord(c)<32 for c in q)):return json.dumps({'status':'invalid request','format':'one plain citation, topic or identifier'})
 request={'request_id':uid,'kind':'bibliographic_discovery' if q.lower().startswith('search:') else 'obtain_paper','query':q}
 log(queue/'events.jsonl',dict(started=t,request=request))
 try:
  cat=json.loads((papers/'catalogue.json').read_text())['files'];s=q.removeprefix('arXiv:').strip()
  match=next((x for x in cat if x['name']==q or x['url']==q or re.fullmatch(r'\d{4}\.\d{4,5}(?:v\d+)?',s) and x['url'].endswith('/'+s)),None)
  if match:
   need(sha((papers/match['name']).read_bytes())==match['sha256'],'catalogue drift')
   result={'status':'delivered','paper':match,'path':'/papers/'+match['name']}
  elif re.fullmatch(r'\d{4}\.\d{4,5}(?:v[1-9]\d*)?',s):
   import fcntl
   with (bank/'acquisition.lock').open('ab') as lk:
    fcntl.flock(lk,fcntl.LOCK_EX);meta,pdf,txt=fetch(s,bank)
    for ext,b in [('.pdf',pdf),('.txt',txt)]:
     p=papers/(meta['version']+ext);origin=bank/p.name
     if not origin.exists():origin.write_bytes(b)
     need(origin.read_bytes()==b,'conflicting version')
     if not p.exists():p.write_bytes(b)
     need(p.read_bytes()==b,'delivery drift')
   result={'status':'delivered','paper':meta,'path':'/papers/'+meta['version']+'.pdf'}
  elif request['kind']=='bibliographic_discovery':
   need('://' not in q and len(q[7:].strip())>2,'bibliography only')
   result={'status':'identities','registry':'Crossref','entries':search(q[7:])}
   if not result['entries']:raise LookupError()
  else:raise LookupError()
 except Exception as exc:
  result={'status':'pending bibliographic review','request_id':uid,'reason':type(exc).__name__}
  with (queue/(uid+'.pending.json')).open('x')as f:json.dump(request,f)
 log(queue/'events.jsonl',dict(completed=now(),request_id=uid,result=result))
 return json.dumps(result,ensure_ascii=True)
if __name__=='__main__':
 print(handle(sys.argv[1],*[Path(k) for k in sys.argv[2:]]))
