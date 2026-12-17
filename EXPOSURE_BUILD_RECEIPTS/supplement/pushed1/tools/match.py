"""Private paired research controller. No opt-out of the launch gate. No credentials in trial mounts."""
from pathlib import Path
import subprocess as sp,sys,os,time,json,hashlib,shutil,secrets,concurrent.futures,stat,threading,resource
sys.path.insert(0,str(Path(__file__).resolve().parent))
from runtime import ROOT,Session,sha,save,utc,require
from paper_service import handle,log
kit=ROOT/'strong_exposure_20261215'
control=ROOT/'control'
def pairs(items):
 r={}
 for k,v in items:
  require(k not in r,'duplicate key');r[k]=v
 return r
def read(p):
 def invalid(v):raise ValueError(v)
 return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_constant=invalid)
def hashfile(p):
 with open(p,'rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def hashdir(path):
 require(path.is_dir() and not path.is_symlink(),'input root')
 h=hashlib.sha256()
 for p in sorted(path.rglob('*')):
  st=p.lstat()
  if stat.S_ISDIR(st.st_mode):continue
  require(stat.S_ISREG(st.st_mode) and st.st_nlink==1 and p.name not in ('.git','.gitmodules'), 'nonordinary file')
  h.update(json.dumps([p.relative_to(path).as_posix(),st.st_mode&511,st.st_size,hashfile(p)],ensure_ascii=True).encode()+b'\n')
 return h.hexdigest()
