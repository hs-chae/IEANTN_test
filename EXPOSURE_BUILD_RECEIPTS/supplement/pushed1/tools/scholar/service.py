"""Single-query, stateless academic relay. Runs with no access to a research filesystem."""
import sys,os,json,math,hashlib,html,re,time,unicodedata,urllib.request as ur,urllib.parse as url,xml.etree.ElementTree as ET
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from legacy import plain,need,sha,fetch
import fitz
BOOK=Path('/common')
OUT=Path('/out')
audit=[]
def clean(s,n=240):
 s=html.unescape(str(s or ''))
 s=re.sub('<[^>]{0,400}>',' ',s)
 s=re.sub(r'(?i)(?:https?|file|ftp)://\S+',' ',s)
 return ' '.join(''.join(c if c.isprintable() else ' 'for c in s).split())[:n]
def doi(s):
 d=str(s or '').lower().removeprefix('https://doi.org/').strip()
 return d if re.fullmatch(r'10\.[0-9]{4,9}/[a-z0-9./:;_()<>+=-]{1,210}',d)and '..'not in d and '//'not in d else ''
def aid(s):
 m=re.fullmatch(r'(?:arxiv:\s*)?(\d{4}\.\d{4,5}(?:v[1-9]\d*)?)',s.strip(),re.I)
 return m[1]if m else ''
def wk(s):
 return s.upper()if re.fullmatch(r'W\d{5,14}',s,re.I)else ''
def pub(host,path,params={},binary=False):
 need(host in {'api.semanticscholar.org','api.openalex.org','api.crossref.org','export.arxiv.org','arxiv.org','www.ams.org','eudml.org','www.numdam.org','www.renyi.hu','projecteuclid.org','link.springer.com','www.cambridge.org','www.mathnet.ru','mathscinet.ams.org','academic.oup.com','www.sciencedirect.com','doi.org','www.jstor.org','combinatorics.org','math.colgate.edu','www.emis.de','www.impan.pl','www.degruyter.com','www.ams.org','people.maths.bris.ac.uk','www.aimsciences.org','journals.sagepub.com','www.tandfonline.com'},'review required')
 from filtering import verify
 verify(path)
 uri='https://'+host+path+('?' +url.urlencode(params)if params else '')
 need(url.urlsplit(uri).netloc==host and path.startswith('/') and not path.startswith('//'),'host')
 class Origin(ur.HTTPRedirectHandler):
  def redirect_request(self,r,fp,code,msg,h,u):
   from filtering import verify
   verify(u);dest=url.urlsplit(u)
   need(dest.scheme=='https' and dest.netloc==host,'publisher change')
   return super().redirect_request(r,fp,code,msg,h,u)
 entry=dict(host=host,request_digest=sha(uri.encode()))
 audit.append(entry)
 size=64*1024**2 if binary else 6*1024**2
 with ur.build_opener(Origin).open(ur.Request(uri,headers={'User-Agent':'AcademicMetadataRelay/1.0'}),timeout=16)as f:
  buf=f.read(size+1);need(len(buf)<=size and f.status==200,'response')
 entry.update(bytes=len(buf),sha256=sha(buf))
 return buf
def source(k,title,authors,ab='',ar='',d='',w='',year=None):
 title=clean(title,460)
 need(title and len(title)>=3,'title')
 ar=aid(ar);d=doi(d);w=wk(w)
 if not ar and d.startswith('10.48550/arxiv.'):ar=aid(d.split('arxiv.')[-1])
 need(ar or d or w,'identifier')
 return {a:b for a,b in dict(source=k,title=title,authors=[clean(x,92)for x in authors[:12] if x],abstract=clean(ab,1450),arxiv=ar,doi=d,work=w,year=str(year) if str(year).isdigit()else '').items()if b}
def oa(x):
 need(x['type'] in {'article','preprint','book-chapter','dissertation','review','proceedings-article','book','report','posted-content','erratum'},'unrelated type')
 ix=x.get('abstract_inverted_index') or {}
 ab=' '.join(w for i,w in sorted((i,w)for w,V in ix.items() for i in V))
 a=''
 for loc in x.get('locations',[]):
  m=re.fullmatch(r'https?://(?:www\.)?arxiv.org/(?:abs|pdf)/(\d{4}\.\d{4,5}(?:v\d+)?)(?:\.pdf)?',str(loc.get('landing_page_url') or loc.get('pdf_url')))
  if m:a=m[1];break
 return source('OpenAlex',x['title'],[v['author']['display_name']for v in x.get('authorships',[])],ab,a,x.get('doi'),x['id'].split('/')[-1],x.get('publication_year'))
def cr(x):
 need(x['type'] in ['posted-content','journal-article','book-chapter','proceedings-article','dissertation','report','monograph','book'],'unrelated type')
 return source('Crossref',x['title'][0],[' '.join([a.get('given',''),a.get('family','')]) for a in x.get('author',[])],x.get('abstract'),d=x['DOI'],year=x.get('published',{}).get('date-parts',[[None]])[0][0])
def parse(ar):
 need(b'<!ENTITY'not in ar and b'<!DOCTYPE'not in ar,'xml')
 root=ET.fromstring(ar)
 for e in root.findall('{*}entry'):
  ar=e.findtext('{*}id').split('/')[-1]
  if not aid(ar):continue
  yield source('arXiv',e.findtext('{*}title'),[x.text for x in e.findall('{*}author/{*}name')],e.findtext('{*}summary'),ar,e.findtext('{*}doi'),year=e.findtext('{*}published')[:4])
def collect(fn,items):
 result=[]
 for item in items:
  try:result.append(fn(item))
  except (ValueError,KeyError,IndexError,TypeError):continue
 return result
def oa_records(**kw):
 params={'per_page':25,'select':'id,title,authorships,publication_year,doi,abstract_inverted_index,locations,type'};params.update(kw)
 return collect(oa,json.loads(pub('api.openalex.org','/works',params))['results'])
def ar_records(**kw):
 return list(parse(pub('export.arxiv.org','/api/query',{'max_results':15,**kw})))
def cr_records(q):
 return collect(cr,json.loads(pub('api.crossref.org','/works',{'query.bibliographic':q,'rows':25,'select':'title,author,DOI,type,published,abstract'}))['message']['items'])
def lookup(key):
 if aid(key):
  v=aid(key).split('v')[0]
  try:return lookup('10.48550/arxiv.'+v)
  except Exception:
   t=ar_records(id_list=aid(key))[0]; need(t.get('doi') and not t['doi'].startswith('10.48550/'),'no mapped DOI')
   return lookup(t['doi'])
 u=wk(key)or('https://doi.org/'+url.quote(doi(key),safe='/') if doi(key)else '')
 need(u,'scholarly identifier')
 data=json.loads(pub('api.openalex.org','/works/'+u))
 need((wk(key)and data['id'].endswith('/'+wk(key)))or(doi(key) and doi(data.get('doi'))==doi(key)),'registry mismatch')
 return data
def direct(k):
 if aid(k):return ar_records(id_list=aid(k))[0]
 try:return oa(lookup(k))
 except Exception:
  need(doi(k),'unknown identity')
  rec=cr(json.loads(pub('api.crossref.org','/works/'+url.quote(doi(k),safe='')))['message'])
  need(rec.get('doi')==doi(k),'DOI mismatch');return rec
def terms(q):
 words=re.findall(r'[a-z0-9α-ω]{2,}',unicodedata.normalize('NFKD',q.lower()))
 omit='how can does there are any the for on some has using with under these into every each from which what why without and for where about near that have for paper papers give such find prove theorem statements this than who result results known valid please possible such sharper explicitly assuming could will by at all one in it is as an of to we do be you if or so'.split()
 return list(dict.fromkeys(w for w in words if w not in omit))
def expand(q):
 for x,y in [('π(',' prime counting function pi ('),('ψ(',' Chebyshev function psi ('),('θ(',' Chebyshev theta function ('),('σ(',' sum of divisors ('),('ζ(',' zeta function ('),('√',' square root '),('∆',' difference ')]:
  q=q.replace(x,y)
 return re.sub(r'(?i)\bRH\b','Riemann hypothesis',q)
def vectors(texts):
 import numpy as np,onnxruntime as o
 from tokenizers import Tokenizer
 t=Tokenizer.from_file('/model/tokenizer.json');t.enable_padding();t.enable_truncation(170)
 v=o.SessionOptions();v.intra_op_num_threads=2;v.inter_op_num_threads=1
 model=o.InferenceSession('/model/model_quantized.onnx',v,providers=['CPUExecutionProvider'])
 vec=[]
 for i in range(0,len(texts),12):
  enc=t.encode_batch(texts[i:i+12])
  z={k:np.asarray([getattr(a,f)for a in enc],dtype='int64')for k,f in zip(['input_ids','token_type_ids','attention_mask'],['ids','type_ids','attention_mask'])}
  words=model.run(None,z)[0];w=z['attention_mask'][:,:,None]
  x=(words*w).sum(axis=1);vec.extend(x/np.maximum(np.linalg.norm(x,axis=1,keepdims=True),1e-20))
 return np.asarray(vec)
def ranked(q,records):
 q=expand(q)
 unique={}
 for e in records:
  k=' '.join(re.findall(r'\w+',e['title'].lower()))
  if k not in unique:unique[k]=e.copy()
  else:
   u=unique[k]
   for a in ('work','abstract','doi','arxiv'):
    if e.get(a) and not u.get(a):u[a]=e[a]
 titles=[expand(e['title']+' '+e.get('abstract','')[:850])for e in unique.values()]
 need(titles,'no academic results')
 v=vectors([q]+titles)
 weights=v[1:]@v[0]
 keys=set(terms(q))
 def score(i):
  doc=set(terms(titles[i]))
  return float(weights[i])+.25*len(doc&keys)/max(1,len(keys))
 pool=list(unique.values())
 return [pool[j] for j in sorted(range(len(pool)),key=score,reverse=True)[:8]]
def search(q):
 txt=' '.join(terms(expand(q))[:16])or q
 top=terms(txt)[:6]
 combined=' AND '.join('all:'+w for w in top[:4])
 fs=[lambda:oa_records(search=txt),lambda:cr_records(txt),lambda:ar_records(search_query=combined),lambda:oa_records(search=' '.join(top[:4]))]
 def go(f):
  try:return f()
  except Exception as e:audit.append({'failed_index':type(e).__name__});return []
 with ThreadPoolExecutor(max_workers=4)as ex:items=sum(ex.map(go,fs),[])
 return ranked(q,items)
def links(mode,q):
 seed=lookup(q)
 if mode=='citations':
  try:return oa_records(filter='cites:'+seed['id'].split('/')[-1],sort='cited_by_count:desc')[:10]
  except Exception:
   d=doi(seed.get('doi'));need(d,'citation DOI required')
   data=json.loads(pub('api.semanticscholar.org','/graph/v1/paper/DOI:'+url.quote(d,safe='/')+'/citations',{'fields':'title,externalIds,authors,year','limit':10}))
   def from_ss(e):
    r=e['citingPaper'];ex=r.get('externalIds')or {}
    return source('Semantic Scholar',r['title'],[a.get('name')for a in r['authors']],ar=ex.get('ArXiv')or '',d=ex.get('DOI'),year=r.get('year'))
   return collect(from_ss,data['data'])
 ids=[w.split('/')[-1]for w in seed['referenced_works' if mode=='references' else 'related_works'][:30]]
 need(ids and all(wk(a)for a in ids),'index has no edges')
 try:hits=oa_records(filter='openalex:'+'|'.join(ids))
 except Exception:
  hits=[]
  for k in ids[:6]:
   try:hits.append(oa(lookup(k)))
   except Exception:pass
 need(all(p['work']in ids for p in hits),'edge mismatch')
 return hits[:10] if mode=='references'else ranked(seed['title'],hits)
def artifact(meta,raw,txt):
 need(raw.startswith(b'%PDF-') and sha(raw)==meta['sha256'] and sha(txt)==meta['text_sha256'],'hash')
 (OUT/'article.pdf').write_bytes(raw);(OUT/'article.txt').write_bytes(txt)
 return dict(status='delivered',paper=meta)
def obtain_arxiv(ident):
 meta,p,t=fetch(ident,OUT)
 need(ident.split('v')[0]==meta['version'].split('v')[0],'identifier mismatch')
 meta['title']=clean(meta.get('title'),460);meta['authors']=clean(meta.get('authors'),350)
 audit.append(dict(host='arxiv.org',source=meta['version'],bytes=len(p),sha256=sha(p)))
 return artifact(meta,p,t)
def obtain(key):
 if aid(key):return obtain_arxiv(aid(key))
 db=lookup(key);meta=oa(db)
 if meta.get('arxiv'):return obtain_arxiv(meta['arxiv'])
 for item in db.get('locations',[]):
  link=item.get('pdf_url')
  if not link:continue
  u=url.urlsplit(link)
  if u.scheme!='https' or u.query or u.fragment:continue
  try:
   raw=pub(u.netloc,u.path,binary=True)
   need(raw.startswith(b'%PDF-'),'type')
   with fitz.open(stream=raw,filetype='pdf') as doc:
    need(len(doc)>0 and not doc.needs_pass and not doc.embfile_count(),'type')
    text='\n\f\n'.join(p.get_text()for p in doc)
    title=''.join(terms(meta['title']))
    need(len(title)>11 and title in ''.join(terms(text[:5500])),'title')
   txt=text.encode()
   return artifact(dict(**meta,url=link,version='indexed publisher copy',sha256=sha(raw),text_sha256=sha(txt)),raw,txt)
  except Exception:continue
 raise ValueError('manual acquisition')
def main(q):
 need(0<len(q)<=512 and all(c.isprintable() for c in q),'query')
 need(not re.search(r'://|www\.|@|[/\\]home/|/work/|/network/|/proc/|file:|[.]git\b',q,re.I),'academic identifiers only')
 m=re.fullmatch(r'(?i)(semantic|search|theorem|keywords|references|related|citations|abstract|paper)\s*:\s*(.+)',q)
 mode,k=(m[1].lower(),m[2].strip())if m else ('auto',q)
 if not m and q in ('_probe_',):
  return dict(status='probe',clean=not any(Path(p).exists()for p in ['/work','/network','/private','/records','/root/.codex','/home','/common/.git']) and not os.getenv('CODEX_HOME'),uid=os.getuid())
 if mode in ('search','semantic','theorem','keywords'):return dict(status='results',entries=search(k))
 if mode in ('references','citations','related'):
  rows=links(mode,k);need(rows,'no edges')
  return dict(status=mode,entries=rows)
 if mode=='abstract':return dict(status='metadata',entries=[direct(k)])
 if aid(k)or doi(k)or wk(k):return obtain(k)
 return dict(status='results',entries=search(k))
from filtering import filtered,verify,audit_content,document
def supplement(k):
 # Only a registered relation on a paper. Never fetch a user-supplied URL.
 key=doi(k); need(key,'provide parent DOI')
 rec=json.loads(pub('api.crossref.org','/works/'+url.quote(key,safe='')))['message']
 need(doi(rec['DOI'])==key,'parent')
 verify(json.dumps(cr(rec)))
 rows=[]
 for item in rec.get('relation',{}).get('is-supplemented-by',[]):
  if item.get('id-type')=='doi' and doi(item['id']):
   try:rows.append(direct(doi(item['id'])))
   except Exception:
    try:return obtain(doi(item['id']))
    except Exception:pass
 need(rows,'no registered supplements')
 return dict(status='metadata',entries=rows,kind='registered supplements with paper identifiers')
def screen(q):
 verify(q)
 v=supplement(q.split(':',1)[1].strip()) if q.lower().startswith('supplements:')else main(q)
 if v.get('status')=='delivered':
  body=(OUT/'article.txt').read_bytes()
  document((OUT/'article.pdf').read_bytes(),body)
  audit_content(body.decode(),vectors)
 v=filtered(v)
 audit_content(json.dumps(v,ensure_ascii=False),vectors)
 return v

if __name__=='__main__':
 q=sys.stdin.read(1500)
 try:v=screen(q)
 except Exception as e:
  audit.append(dict(held=type(e).__name__,detail=sha(str(e).encode())))
  v=dict(status='review',reason=type(e).__name__)
 (OUT/'audit.json').write_text(json.dumps(audit,sort_keys=True))
 print(json.dumps(v,sort_keys=True))
