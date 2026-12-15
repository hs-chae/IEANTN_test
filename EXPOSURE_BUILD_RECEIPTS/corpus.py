"""Reconstruct the common corpus from authenticated originals. Run in a clean directory."""
from pathlib import Path
import hashlib,json,sys,urllib.request,urllib.parse
import fitz
def digest(b):return hashlib.sha256(b).hexdigest()
def build(dest,rows,local):
 out=Path(dest);out.mkdir(exist_ok=False)
 if len(set(r['name'] for r in rows))!=len(rows):raise ValueError("collision")
 for row in rows:
  name=row['name']
  if Path(name).name!=name or not name.endswith('.pdf'):raise ValueError(name)
  if name in local:pdf=local[name].read_bytes()
  else:
   body=urllib.parse.urlencode(row['form']).encode() if row.get('form') else None
   with urllib.request.urlopen(row['url'],data=body,timeout=120) as f:pdf=f.read()
  if digest(pdf)!=row['sha256'] or not pdf.startswith(b'%PDF'):raise ValueError(name)
  with fitz.open(stream=pdf,filetype='pdf') as book:
   txt='\n\f\n'.join(page.get_text() for page in book).encode()
   info={'pages':len(book),'bytes':len(pdf),'text_sha256':digest(txt)}
  for k,v in info.items():
   if row.get(k,v)!=v:raise ValueError((name,k))
   row[k]=v
  (out/name).write_bytes(pdf);(out/(Path(name).stem+'.txt')).write_bytes(txt)
 rows.sort(key=lambda x:x['name'])
 cat=(json.dumps(dict(pymupdf=fitz.VersionBind,files=rows),sort_keys=True,indent=2,ensure_ascii=True)+'\n').encode()
 (out/'catalogue.json').write_bytes(cat)
 print(len(rows),digest(cat))
if __name__=='__main__':
 cat=json.loads(Path(sys.argv[1]).read_text())
 if cat['pymupdf']!=fitz.VersionBind:raise ValueError('PyMuPDF version')
 local={p.name:p for root in sys.argv[3:] for p in Path(root).glob('*.pdf')}
 build(sys.argv[2],cat['files'],local)
