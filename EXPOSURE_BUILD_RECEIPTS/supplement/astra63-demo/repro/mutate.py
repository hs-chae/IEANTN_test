"""Exercise the actual score CLI on altered copies under three Python optimization levels."""
import tempfile,subprocess as sp,sys,json,gzip,shutil,hashlib,copy
from pathlib import Path
source=Path(__file__).resolve().parents[1]
def require(p,msg):
 if not p:raise ValueError(msg)
def run(root,expected,mode):
 r=sp.run([sys.executable,'-IB',*mode,root/'repro/analyze.py'],capture_output=True)
 require((r.returncode==0)==expected,('CLI',r.stderr[-320:]))
with tempfile.TemporaryDirectory()as tmp:
 root=Path(tmp)/'bundle'
 shutil.copytree(source,root,ignore=shutil.ignore_patterns('*.ttf','REPORT.html','*.jsonl.gz'))
 data=root/'study/trials.json.gz'
 original=data.read_bytes()
 digest=(root/'study/trials.sha256').read_bytes()
 d=json.loads(gzip.decompress(original));z=d['sessions']
 def take(f):return next(x for x in z if f(x))
 tests=['block','profile','paper-only','judgment','missing-file','false-status','read-control','digest','duplicate']
 if any(x.get('typed',{}).get('checked')for x in z):tests.append('axiom')
 modes=[[],['-O'],['-OO']]
 for mode in modes:run(root,True,mode)
 for name in tests:
  d=json.loads(gzip.decompress(original));z=d['sessions']
  if name=='block':d['blocks'].pop()
  if name=='profile':z[1]['profile']=z[0]['profile']
  if name=='paper-only':take(lambda v:'-NL-'in v['key'] and v['events'])['events'][0]['reads'].append('network/GUIDE.md')
  if name=='judgment':take(lambda v:v['review'])['review'][0]['judgment']['target']='yes'
  if name=='missing-file':take(lambda v:v['files'])['files'][0][1]='0'*64
  if name=='false-status':d['blocks'][-1]['ok'][0]=1
  if name=='read-control':z[0]['checks']['fresh']=False
  if name=='axiom':take(lambda v:v.get('typed',{}).get('checked'))['typed']['audit']='0'*64
  raw=json.dumps(d).encode()
  if name=='duplicate':raw=b'{"sessions":[],'+raw[1:]
  data.write_bytes(gzip.compress(raw,mtime=0))
  h=hashlib.sha256(raw).hexdigest() if name!='digest'else '0'*64
  (root/'study/trials.sha256').write_text(h+'\n')
  for mode in modes:run(root,False,mode)
  print(name,'rejected in all modes')
