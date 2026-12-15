"""Reconstruct and validate the scientist's exact data tree without executing any of its contents."""
from pathlib import Path
import gzip,sys,hashlib,os,zipfile,tarfile,json,stat,base64,collections,tempfile
def need(ok,why):
 if not ok:raise ValueError(why)
def sha(b):return hashlib.sha256(b).hexdigest()
def stream(p):
 with gzip.open(p,'rt')as z:
  for line in z:yield json.loads(line)
def rooted(root,k):
 need(isinstance(k,str) and k and str(Path(k))==k and not k.startswith('/') and not set(Path(k).parts)&{'..','.','.git','.gitmodules'},k)
 dest=root/k
 need(dest.resolve().is_relative_to(root)and not dest.is_symlink(),k)
 return dest
def content(root):
 h=hashlib.sha256();count=0
 for p in sorted(root.rglob('*')):
  st=p.lstat()
  if stat.S_ISDIR(st.st_mode):continue
  need(stat.S_ISREG(st.st_mode)and st.st_nlink==1 and st.st_mode&511==292,p)
  h.update(json.dumps([p.relative_to(root).as_posix(),292,st.st_size,sha(p.read_bytes())],ensure_ascii=True).encode()+b'\n')
  count+=1
 return h.hexdigest(),count
def archive(p,lookup,write):
 found=set()
 def take(name,member):
  if name not in lookup:return
  need(name not in found,name);found.add(name)
  with member() as m:write(lookup[name],m.read())
 if p.suffix.lower()=='.zip':
  with zipfile.ZipFile(p)as z:
   for f in z.infolist():
    if not f.is_dir():take(f.filename,lambda:z.open(f))
 else:
  with tarfile.open(p,'r|*')as z:
   for f in z:
    if f.isfile():take(f.name,lambda:z.extractfile(f))
 need(set(lookup)==found,p)
def main(repo,bundle,dest):
 repo=repo.resolve(strict=True);bundle=bundle.resolve(strict=True)
 dest=dest.resolve();need(not dest.exists()and not dest.is_relative_to(repo),'use fresh external destination')
 meta=json.loads((bundle/'export.json').read_text())
 for k,h in meta['locks'].items():need(sha(rooted(bundle,k).read_bytes())==h,k)
 byhash=collections.defaultdict(list);done=set();seen=set()
 for k,h in stream(bundle/'visible.jsonl.gz'):
  need(k not in seen,k);seen.add(k);byhash[h].append(k)
 with tempfile.TemporaryDirectory(dir=dest.parent)as tmp:
  path=Path(tmp)/'science';path.mkdir()
  def write(h,b):
   need(h in byhash and h not in done and sha(b)==h,h);done.add(h)
   for k in byhash[h]:
    p=rooted(path,k);p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb')as f:f.write(b)
    p.chmod(0o444)
  ar=collections.defaultdict(dict)
  for h,kind,k,name in stream(bundle/'providers.jsonl.gz'):
   if kind=='file':write(h,rooted(repo,k).read_bytes())
   elif kind=='member':
    need(name not in ar[k],k);ar[k][name]=h
   else:need(kind=='overlay' and name is None and k is None,kind)
  for k,lookup in ar.items():
   src=rooted(repo,k);need(sha(src.read_bytes())==meta['archives'][k],k);archive(src,lookup,write)
  for h,source in stream(bundle/'supplement.jsonl.gz'):write(h,base64.b64decode(source,validate=True))
  need(done==set(byhash)and len(seen)==meta['count'],'coverage')
  digest,count=content(path)
  need(digest==meta['sha256']and count==meta['count'],'input drift')
  need(not dest.exists(),'occupied output');path.rename(dest)
  print(count,digest)
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
