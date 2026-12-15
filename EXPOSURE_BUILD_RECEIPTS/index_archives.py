"""Catalogue source bytes, never execute archived programs or extract archive permissions."""
from pathlib import Path, PurePosixPath
import zipfile,tarfile,subprocess as sp,hashlib,json,stat,sys,gzip,collections
n=Path(sys.argv[1]); out=Path(sys.argv[2]); out.mkdir(exist_ok=False)
arc={}; issues=[]; ext=collections.Counter()
def info(q,src,kind,name,size):
 path=PurePosixPath(name)
 if kind!='file' or path.is_absolute() or '..' in path.parts or '\\' in name:
  issues.append((q,kind,name));return
 h=hashlib.sha256();total=0
 while True:
  b=src.read(2**18)
  if not b:break
  h.update(b);total+=len(b)
 if total!=size:raise ValueError(name)
 write([q,name,size,h.hexdigest()])
 ext[path.suffix]+=1
 arc[q]['entries']+=1;arc[q]['bytes']+=size
 if path.suffix.lower() in ('.lean','.c','.cc','.cu','.cpp','.h','.hpp','.inc','.py'):arc[q]['source']+=1
 if path.suffix.lower()=='.pdf':arc[q]['pdf'].append(name)
with gzip.GzipFile(filename=str(out/'archive-members.jsonl.gz'),mode='wb',mtime=0) as f:
 def write(row):f.write((json.dumps(row,ensure_ascii=True)+'\n').encode())
 for q in sorted(sp.check_output(['git','-C',n,'ls-files','-co','--exclude-standard','-z']).decode().split('\0')):
  if not q.endswith(('.zip','.tar.gz','.tgz','.tar.xz','.tar','.tar.bz2')):continue
  a=n/q;arc[q]=dict(sha256=hashlib.sha256(a.read_bytes()).hexdigest(),entries=0,bytes=0,source=0,pdf=[])
  if q.endswith('.zip'):
   with zipfile.ZipFile(a) as z:
    for row in z.infolist():
     if row.is_dir():continue
     with z.open(row) as src:info(q,src,'link' if stat.S_ISLNK(row.external_attr>>16) else 'file',row.filename,row.file_size)
  else:
   with tarfile.open(a,'r|*') as t:
    for row in t:
     if not row.isdir():info(q,t.extractfile(row) if row.isfile() else None,'file' if row.isfile() else 'special',row.name,row.size)
  print(q,arc[q]['entries'],arc[q]['source'],len(arc[q]['pdf']),flush=True)
(out/'archives.json').write_text(json.dumps(dict(sources=arc,skipped=issues,extensions=ext),indent=1)+'\n')
