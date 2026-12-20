from pathlib import Path
import json,hashlib,gzip,re
from fractions import Fraction as F
base=Path(__file__).resolve().parents[1]
study=base/'study'
def need(ok,why):
 if not ok:raise ValueError(why)
def digest(b):return hashlib.sha256(b).hexdigest()
def strict(rows):
 d={}
 for k,v in rows:
  need(k not in d,'duplicate field')
  d[k]=v
 return d
def invalid(x):raise ValueError(x)
def decode(b):return json.loads(b,object_pairs_hook=strict,parse_constant=invalid)
def load(p):
 b=p.read_bytes()
 return decode(gzip.decompress(b)if p.suffix=='.gz'else b)
def save(p,z):
 p.parent.mkdir(parents=True,exist_ok=True)
 b=(json.dumps(z,ensure_ascii=False,indent=1,sort_keys=True,allow_nan=False)+'\n').encode()
 if p.suffix=='.gz':b=gzip.compress(b,mtime=0)
 t=p.with_name(p.name+'.part')
 t.write_bytes(b);t.replace(p)
