from pathlib import Path
import hashlib,fitz,json,shutil,re
book=Path('corpus/common');v=json.loads(Path('receipts/initial.json').read_bytes())
for e in json.loads(Path('receipts/fetched.json').read_bytes()):
 v['files'].append(e)
 for s in ('.pdf','.txt'):
  f=(Path('scratch/fetched')/e['name']).with_suffix(s)
  shutil.copy2(f,book/f.name)
out=[]
for x in v['files']:
 f=book/x['name'];t=f.with_suffix('.txt')
 if hashlib.sha256(f.read_bytes()).hexdigest()!=x['sha256'] or hashlib.sha256(t.read_bytes()).hexdigest()!=x['text_sha256']:raise ValueError('material')
 p=fitz.open(f)
 if len(p)!=x['pages']or p.embfile_count()or any(re.search(r'/(JavaScript|Launch|EmbeddedFile|RichMedia)\b',p.xref_object(j))for j in range(1,p.xref_length())):raise ValueError(f)
 out.append([f.name,'passed',x['sha256'],x['text_sha256']])
(book/'catalogue.json').write_text(json.dumps(v,indent=1)+'\n')
Path('receipts/common.json').write_text(json.dumps(out,indent=1)+'\n')
print(len(out))
