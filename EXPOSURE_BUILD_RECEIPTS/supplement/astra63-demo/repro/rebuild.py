"""Clean-room rerun of case evidence. A writable private replay root is required."""
from pathlib import Path
import sys,subprocess as sp,shutil,os,secrets,re,json,gzip,hashlib,concurrent.futures,shlex
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import base,sha,parse,require,load,analyze
def sandbox(w,args,arm=None):
 cmd=['/usr/bin/python3','-I',root/'tools/isolated_compute.py','--work',w,'--timeout','1200']
 if arm and arm!='NL':cmd.extend(['--network-input',root/'compute/network'/arm])
 return sp.run([*cmd,'--',*args],capture_output=True)
def stage():
 w=root/'compute/work'/('rerun'+secrets.token_hex(12));w.mkdir(mode=0o700);return w
def coordinator():
 w=stage();shutil.copytree(base/'proofs',w/'proofs')
 v=sandbox(w,['/bin/bash','proofs/check.sh','/network','/work/res'],'formal')
 if v.returncode:print(v.stdout[-1000:],v.stderr[-1000:])
 require(not v.returncode and v.stdout==(base/'study/coordinator.txt').read_bytes(),'coordinator')
 print('Four coordinator closures reproduced',flush=True)
def build(v):
 k=v['key'];files=dict(v['files']);src=base/'study/artifacts'/k
 def copy(w):
  for n,h in files.items():
   require(re.fullmatch(r'[\w][\w.+-]*',n) and sha((src/n).read_bytes())==h,'file')
   shutil.copyfile(src/n,w/n)
 if 'typed'in v:
  a=v['typed']
  if 'Answer.lean' not in files:
   require(not a['checked'],'missing');return
  w=stage();copy(w)
  shutil.copyfile(root/'compute/network/full/tools/prove.py',w/'offline_build.py')
  sp.run([sys.executable,'-IB',base/'port/audit.py',w/'Audit.lean'],check=True)
  args=shlex.split(a['cmd']);require(args[:3]==['python3','-IB','offline_build.py'] and args[-4:]==['--out','/work/build','Answer','Audit'],'builder')
  shutil.copyfile(base/'repro/meter.py',w/'timing.py')
  r=sandbox(w,['python3','-IB','timing.py',*args],k.split('-')[3])
  require(r.returncode==0,'timing '+k)
  meter=parse(r.stderr)
  require(meter['log']==sha(r.stdout),'meter log')
  r.returncode=meter['rc']
  log=(w/'build/Audit.txt').read_text() if (w/'build/Audit.txt').exists() else ''
  ok=r.returncode==0 and bool(re.search(r'^VISITED [0-9]+$',log,re.M)) and all(log.splitlines().count("'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]")==1 for n in ['deliver','consumed'])
  require(ok==a['checked']and a['rc']==r.returncode,'proof '+k)
  if ok:
   require(sorted(set(re.findall(r'^LIBRARY (\S+)',log,re.M)))==a['library'],'dependency')
   built=parse((w/'build/compiled.json').read_bytes())['modules']
   require({x:z['source'] for x,z in built.items()}=={x:z['source'] for x,z in a['build'].items()},'imports')
  print(k,'typed',ok,flush=True)
  return meter
 for x in v['meter']:
  n=x['name'];w=stage();copy(w);lean=n.endswith('.lean')
  args=['lean','-j2','-o','/work/out.olean','--',n]if lean else ['python3','-IB',n]
  r=sandbox(w,args)
  log=r.stdout+r.stderr
  require(r.returncode==x['rc'],k+' '+n+' exit')
  if lean:
   decls=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log.decode(errors='replace'))
   expect=next(z for z in v['replay']if z['name']==n)
   require([list(z)for z in decls]==expect['axioms'] and r.returncode==expect['rc'],'closure '+k)
  print(k,n,r.returncode,'same bytes' if sha(log)==x['log'] else 'output varies, inspect '+w.name,flush=True)
  if sha(log)!=x['log']:(root/'records'/(w.name+'.diff-output')).write_bytes(log)
if __name__=='__main__':
 root=Path(sys.argv[1]).resolve();keys=set(sys.argv[2:])
 require(keys,'select IDs, coordinator or all')
 pins=load('freeze.json')['frozen_files']
 for x in ['tools/bwrap','tools/isolated_compute.py']:require(sha((root/x).read_bytes())==pins[x],x)
 if 'coordinator'in keys or 'all'in keys:coordinator()
 if keys!={'coordinator'}:
  doc=parse(gzip.decompress((base/'study/trials.json.gz').read_bytes()))
  require(analyze(doc)==load('study/results.json'),'results')
  seats={v['key']:v for v in doc['sessions']}
  require(keys<=set(seats)|{'all','coordinator'},'unknown')
  rows=[v for k,v in seats.items()if k in keys or 'all'in keys]
  with concurrent.futures.ThreadPoolExecutor(max_workers=3)as ex:list(ex.map(build,rows))
