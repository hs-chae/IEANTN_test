from pathlib import Path
import re,subprocess as sp,json,hashlib,fitz,time,collections
book=Path('corpus/common')
base=json.loads(Path('receipts/initial.json').read_bytes())['files']
rx=r'(?i)arxiv(?:\s*[: ]|\.org/(?:abs|pdf)/)\s*(\d{4}\.\d{4,5})'
ids=set()
for f in [*Path('scratch/official').rglob('SOURCES.md'),Path('scratch/pnt/blueprint/src/references.bib'),*[book/x['name'].replace('.pdf','.txt')for x in base]]:
 ids.update(re.findall(rx,f.read_text()))
todo=[i for i in sorted(ids) if i not in str(base)]
print(len(todo),todo,flush=True)
Path('receipts/additions.json').write_text(json.dumps(todo)+'\n')
cache=Path('scratch/fetched');cache.mkdir(exist_ok=True)
out=[]
for i in todo:
 u='https://arxiv.org/pdf/'+i
 f=cache/(i+'.pdf')
 try:
  if not f.exists():
   b=sp.check_output(['curl','-fsSL','--retry','1','--max-time','25',u]);f.write_bytes(b);time.sleep(3)
  with fitz.open(f)as p:
   t='\n'.join(page.get_text() for page in p)
   if p.embfile_count() or re.search(r'IEANTN|exposure.test|strong.lcm|previous.agent|hs.chae|Astra63',t,re.I) or len(t)<1000 or any('/JavaScript' in p.xref_object(j) for j in range(1,p.xref_length())):raise ValueError('hold')
   out.append(dict(name=f.name,url=u,sha256=hashlib.sha256(f.read_bytes()).hexdigest(),pages=len(p),bytes=f.stat().st_size,text_sha256=hashlib.sha256(t.encode()).hexdigest()))
   (cache/(i+'.txt')).write_text(t)
   print(i,p.metadata.get('title')or t[:85].replace('\n',' '),flush=True)
 except Exception as e:print(i,str(e)[:170],flush=True)
Path('receipts/fetched.json').write_text(json.dumps(out,indent=1)+'\n')
