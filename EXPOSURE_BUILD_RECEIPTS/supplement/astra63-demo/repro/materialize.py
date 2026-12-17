"""Regenerate all study views and paper identities from a clean IEANTN_test checkout."""
import hashlib,json,stat,sys,subprocess as sp,os
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def digest(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def tree(path):
 h=hashlib.sha256()
 for p in sorted(path.rglob('*')):
  st=p.lstat()
  if stat.S_ISDIR(st.st_mode):continue
  if not stat.S_ISREG(st.st_mode) or st.st_nlink!=1:raise ValueError(p)
  h.update(json.dumps([p.relative_to(path).as_posix(),st.st_mode&511,st.st_size,digest(p)],ensure_ascii=True).encode()+b'\n')
 return h.hexdigest()
def main(repo,target,*pdf):
 meta=json.loads((root/'freeze.json').read_bytes())
 r=repo/'EXPOSURE_BUILD_RECEIPTS';s=r/'frozen';old=r/'supplement/astra63-rh'
 target.mkdir(exist_ok=False);base=target/'network';base.mkdir()
 def run(*a):sp.run([sys.executable,'-IB','-OO',*a],check=True)
 run(s/'reconstruct.py',repo,s,base/'full')
 for f,h in json.loads((old/'inputs/owner-choice.json').read_bytes())['extension'].items():
  if digest(repo/f)!=h:raise ValueError(f)
  dst=base/'full'/f
  with dst.open('xb')as o:o.write((repo/f).read_bytes())
  dst.chmod(0o664)
 run(root/'design/views.py',base)
 for name,h in meta['inputs'].items():
  g=base/name/'GUIDE.md'
  if name!='full':g.chmod(0o664)
  if tree(base/name)!=h:raise ValueError(name)
 print('All six view digests match',flush=True)
 run(r/'corpus.py',old/'catalogue.json',target/'papers',*pdf)
 cat=target/'papers/catalogue.json'
 given=(old/'catalogue.json').read_bytes()
 expected=json.loads(given)
 expected['files'].sort(key=lambda r:r['name'])
 if json.loads(cat.read_bytes())!=expected:raise ValueError('changed references')
 cat.write_bytes(given)
 for p in (target/'papers').iterdir():p.chmod(0o664)
 if tree(target/'papers')!=meta['papers']:raise ValueError('paper collection')
 print('Papers and transcripts match')
if __name__=='__main__':main(*(Path(p).resolve()for p in sys.argv[1:]))
