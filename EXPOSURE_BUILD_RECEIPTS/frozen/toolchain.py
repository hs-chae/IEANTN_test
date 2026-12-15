"""Digest all generic user-space files bound read-only to computation, including link text."""
from pathlib import Path
import hashlib,json,os,stat,gzip,sys,subprocess as sp
def digest(p):
 if p.is_symlink():return 'link:'+str(p.readlink())
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def scan(folder):
 n=0;h=hashlib.sha256()
 for p in sorted(folder.rglob('*')):
  m=p.lstat().st_mode
  if stat.S_ISDIR(m):continue
  if not stat.S_ISLNK(m) and not stat.S_ISREG(m):raise ValueError(p)
  row=[p.relative_to(folder).as_posix(),m,digest(p)]
  h.update((json.dumps(row)+'\n').encode());n+=1
 return [n,h.hexdigest()]
root=Path(sys.argv[1])
g=scan(root/'compute/generic')
if g!=[133380,'f40449acb073d7665043302d97305e7cb64c9d9e67bc5855971b847dca860b65']:raise ValueError(g)
other={p:scan(Path(p))for p in ['/usr/bin','/usr/lib','/usr/lib64','/usr/include']}
print(json.dumps(dict(generic=g,system=other,system_packages=hashlib.sha256(sp.check_output(['dpkg-query','--show'])).hexdigest(),lean=sp.check_output([root/'compute/generic/lean/bin/lean','--version'],text=True).strip(),controller=sp.check_output(['codex','--version'],text=True).strip(),wrapper=digest(root/'tools/bwrap'),kernel=sp.check_output(['uname','-srmo'],text=True).strip()),sort_keys=True))
