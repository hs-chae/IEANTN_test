"""Original exposure rule. Restore pre-experiment interfaces, skip solved strong variants and their graph edges."""
from pathlib import Path
import sys,hashlib,gzip,subprocess as sp,re,json,shutil
baseline='2a10e721ff645865c45c344333b1934f34c45b41'
science='a35c1ee8cc6c648379b3c0cbe5c854f438dc5795'
originals=['Lcm.v1','Lcm.v2','DudekPlatt.v1','DudekPlatt.v2','DudekPlatt.v3','DudekPlatt.v4']
publications=['DudekPlattNumerics.v'+str(i)for i in range(1,5)]
projects=['DudekPlatt.v3','DudekPlatt.v4','DudekPlatt.v2','DudekPlattNumerics.v4','Lcm.v1','Lcm.v2']
def need(v,s):
 if not v:raise ValueError(s)
def sha(b):return hashlib.sha256(b).hexdigest()
def omit(k):return k.startswith(('RamanujanGap.','RamanujanNumerics.','DudekPlatt.v5.','DudekPlatt.v6.'))
def keep_path(k):
 return not re.match(r'^IEANTN/(Nodes/(RamanujanGap|RamanujanNumerics|DudekPlatt/v[56])/|Bridges/DudekPlatt/QRH\.lean$)',k)
def permit_line(line):
 return not re.match(r'import IEANTN\.(Nodes\.(RamanujanGap|RamanujanNumerics|DudekPlatt\.v[56])\.|Bridges\.DudekPlatt\.QRH\b)',line)
def build(n,out,gpath,pins):
 graph=json.load(gzip.open(gpath));out.mkdir(exist_ok=False)
 rows=graph['conclusions'];kept={k:{key:row[key]for key in ['node','statement','challenge','direct','closure']} for k,row in rows.items() if not omit(k)}
 need(len(kept)==659 and not any(omit(x)for c in kept.values() for x in c['closure']),'lost graph prerequisite')
 report={'version':baseline,'science':science,'confirmed_originals':{},'count':len(kept),'excluded_conclusions':sorted(set(rows)-set(kept)),'changed':{},'omitted':[]}
 def git(*args):return sp.check_output(['git','-C',n,*args])
 def emit(k,b):
  t=out/k;t.parent.mkdir(exist_ok=True,parents=True);t.write_bytes(b)
 old=set(git('ls-tree','-r','--name-only',baseline).decode().splitlines())
 for k in git('ls-tree','-r','--name-only',science).decode().splitlines():
  core=k.startswith('IEANTN/')and k.endswith('.lean') or k in ('IEANTN.lean','lake-manifest.json','lean-toolchain','lakefile.toml','LICENSE')
  isproj=any(k.startswith('Solutions/'+p+'/')for p in projects)
  if not core and not (isproj and (k.endswith(('.lean','.toml','lake-manifest.json','lean-toolchain')))):continue
  if not keep_path(k):report['omitted'].append(k);continue
  b=(n/k).read_bytes()
  original=any(k.startswith('IEANTN/Nodes/'+p.replace('.','/')+'/') for p in originals+publications)or isproj or k.startswith(('IEANTN/Bridges/Lcm/','IEANTN/Bridges/DudekPlatt/','IEANTN/Bridges/DudekPlattNumerics/'))
  if original and k.endswith('.lean'):
   need(k in old and git('show',baseline+':'+k)==b,'original drift '+k);report['confirmed_originals'][k]=sha(b)
  if k in ['IEANTN/Nodes.lean','IEANTN/Bridges.lean']:
   a=b;b=''.join(l for l in b.decode().splitlines(keepends=True) if permit_line(l)).encode()
   report['changed'][k]=[sha(a),sha(b)]
  if k in ("Solutions/Lcm.v1/LcmDev.lean","Solutions/Lcm.v2/LcmDev.lean"):
   need(b.count(b"Finset.prod_le_prod ")==3,k);a=b;b=b.replace(b"Finset.prod_le_prod ","Finset.prod_le_prod₀ ".encode());report["changed"][k]=[sha(a),sha(b)]
  emit(k,b)
 for k in old:
  if k.endswith('.lean') and (any(k.startswith('Solutions/'+p+'/')for p in projects) or any(k.startswith('IEANTN/Nodes/'+p.replace('.','/')+'/')for p in originals+publications)):need(k in report['confirmed_originals'],k)
 emit('conclusions.json',(json.dumps(kept,sort_keys=True,indent=1)+'\n').encode())
 pins.write_text(json.dumps(report,indent=1,sort_keys=True)+'\n')
 print('original Lean files',len(report['confirmed_originals']),'kept',len(kept),'removed',len(rows)-len(kept))
def run(n,out):
 for k in ['']+['Solutions/'+j for j in projects]:
  p=out/k;cache=p/'.lake';cache.mkdir(exist_ok=True)
  if not(cache/'packages').exists():(cache/'packages').symlink_to((n/'.lake/packages').resolve(strict=True),target_is_directory=True)
  print('REBUILD',k or 'IEANTN',flush=True)
  sp.run(['lake','build'],cwd=p,check=True)
if __name__=='__main__':
 n,out,gpath,pins=map(lambda k:Path(k).resolve(),sys.argv[1:5]);build(n,out,gpath,pins)
 if sys.argv[5:]==['--build']:run(n,out)
