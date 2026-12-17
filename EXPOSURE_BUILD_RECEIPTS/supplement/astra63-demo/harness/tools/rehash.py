from pathlib import Path
import gzip,json,hashlib
dest=Path('compute/generic')
def digest(p):
 if p.is_symlink():return 'link:'+str(p.readlink())
 with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def verify(a,b):
 if a!=b:raise ValueError('image')
state=hashlib.sha256();i=0
with gzip.open('compute/generic.jsonl.gz','rb') as f:
 for p in sorted(dest.rglob('*')):
  if p.is_symlink() or p.is_file():
   row=[p.relative_to(dest).as_posix(),p.lstat().st_mode,digest(p)]
   data=(json.dumps(row)+'\n').encode();state.update(data);verify(f.readline(),data);i+=1
print(i,state.hexdigest())
