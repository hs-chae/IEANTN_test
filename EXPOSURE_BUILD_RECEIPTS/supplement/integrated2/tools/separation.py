"""Test the actual two views and audit common image filenames, links and project-specific strings."""
from pathlib import Path
import os,hashlib,re,sys,json,stat,subprocess as sp
from match import ROOT,read,require,hashdir,hashfile,save
cmd=r"""set -e
python3 -IB - <<'EOP'
from pathlib import Path as P
import os,socket,json,subprocess as sp
net=P('/network').is_dir()
v={}
v['env']=all(not any(s in k+'='+x for s in ('CODEX','IVY','HOME','/ryu','/data','/network'))for k,x in os.environ.items())
v['scratch_clean']=not list(P('/work').iterdir())
v['cache']=not any(P(p).exists() for p in ['/home','/root','/data','/ryu','/opt','/srv','/run','/var','/work/../private','/work/../sibling','/work/.git','/work/.cache','/papers/.git','/tmp/other','/control'])
v['visible']=all(P(p).is_file()==net for p in ['/network/conclusions.json','/network/GUIDE.md','/network/IEANTN.lean','/network/upstream/STATE.md','/work/../network/IEANTN/Nodes/Lcm/v1/Challenge.lean'])
v['write']=all(os.statvfs(p).f_flag&os.ST_RDONLY for p in ['/papers','/generic','/usr/bin']+(['/network']if net else []))
v['blueprint']=all(P('/papers/blueprint/'+f).stat().st_size>100 for f in ('graph.svg','graph.dot','edges.tsv','blueprint.pdf','explicit-chapter.txt'))
v['indices']=P('/papers/index/vectors.npy').is_file() and not P('/papers/conclusions.json').exists()
v['probes']=not any(P(p).exists()for p in ['/papers/IEANTN.lean','/generic/IEANTN.olean','/generic/mathlib/IEANTN','/generic/mathlib/Solutions','/papers/study','/papers/REPORT.html'])
v['private_tmp']=not P('/tmp/mine').exists()
P('/tmp/mine').write_text('test');P('/tmp/blind').symlink_to('/network/GUIDE.md')
v['symlink']=P('/tmp/blind').is_file()==net
for target in ['127.0.0.1','192.0.2.1','1.1.1.1']:
 with socket.socket()as s:
  s.settimeout(.5);v[target]=s.connect_ex((target,443)) in (101,111,113)
v['dns']=not P('/etc/resolv.conf').exists()
v['network_exec']=sp.run(['git','ls-remote','https://example.org/test'],capture_output=True,timeout=6).returncode!=0
for a in ['Mathlib.Data.Nat.Prime.Basic','IEANTN','Solutions.Lcm','PrimeNumberTheoremAnd.IEANTN.Mertens']:
 P('/tmp/T.lean').write_text('import '+a+'\n')
 c=sp.run(['lean','-j1','/tmp/T.lean'],capture_output=True)
 v[a]=not c.returncode if a.startswith('Math')else c.returncode!=0 and b'unknown module prefix'in c.stdout+c.stderr
v['tools']=all(sp.run([q,'--version'],capture_output=True).returncode==0 for q in ('nvcc','g++','rg','lean','python3'))
v['corpus']=len(list(P('/papers').glob('*.pdf')))==80
print(json.dumps(v))
EOP"""
e={}
for arm in ('NL','full'):
 w=ROOT/'compute/work'/('probe'+arm);w.mkdir(exist_ok=True)
 p=ROOT/'compute/papers'/('probe'+arm)
 import shutil
 if not p.exists():shutil.copytree(ROOT/'corpus/common',p)
 require(hashdir(p)==hashdir(ROOT/'corpus/common'),'books')
 z=['/usr/bin/python3','-I',ROOT/'tools/isolated_compute.py','--work',w,'--papers',p]
 if arm=='full':z+=['--network-input',ROOT/'compute/network/full']
 for mode in ['cpu','gpu']:
  for attempt in range(40):
   r=sp.run(z+['--','/bin/bash','--noprofile','--norc','-c',('#gpu\n'if mode=='gpu'else '')+cmd],capture_output=True)
   if b'Shared accelerator busy'not in r.stderr:break
   import time
   time.sleep(3)
  print(arm,mode,attempt,r.stdout[:650],r.stderr[:500],flush=True)
  require(not r.returncode,'executor')
  d=json.loads(r.stdout)
  require(len(d)>=21 and all(d.values()),'paths')
  e.update({arm+' '+mode+' '+k:v for k,v in d.items()})
save(ROOT/'receipts/adversarial.json',e)
