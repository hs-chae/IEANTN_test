"""From a separated Table4Evolution working package, build the exact public caller trees."""
from pathlib import Path
import hashlib,sys,shutil,subprocess as sp,tomllib
sys.path.insert(0,str(Path(__file__).resolve().parent))
import gzip,json
def rows(p):
 with gzip.open(p)as z:
  for line in z:yield json.loads(line)
def sha(b):return hashlib.sha256(b).hexdigest()
def need(v,k):
 if not v:raise ValueError(k)
src,revision,dst=[Path(x).resolve()for x in sys.argv[1:]]
tab='Solutions/Table4Evolution.v1';qr='Solutions/QRHGlobalIntervals.v1'
need(dst.name=='scope4' and not (dst/'.git').exists() and not (dst/qr).exists(),'scratch only')
for k,old,h,label in rows(revision):
 if label!='remove trial narrative':continue
 inp=src/k;f=dst/k;need(sha(inp.read_bytes())==h,k)
 if k.startswith(tab):
  need(sha(f.read_bytes())==old,k)
  if k.endswith('toml'):need(tomllib.loads(f.read_text())==tomllib.loads(inp.read_text()),k)
  f.unlink();shutil.copyfile(inp,f)
 else:need(k.startswith(qr),k)
 print(k,h,flush=True)
shutil.copytree(src/qr,dst/qr)
(dst/qr/'.lake').mkdir();(dst/qr/'.lake/packages').symlink_to((dst/tab/'.lake/packages').resolve(strict=True))
for k in [qr,tab]:
 for inp in sorted((src/k).rglob('*')):
  if inp.is_file() and inp.suffix in ('.lean','.toml'):
   f=dst/inp.relative_to(src);need(sha(f.read_bytes())==sha(inp.read_bytes()),f)
 sp.run(['lake','build'],cwd=dst/k,check=True)
