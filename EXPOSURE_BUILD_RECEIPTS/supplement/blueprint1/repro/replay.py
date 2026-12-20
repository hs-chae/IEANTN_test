"""Repeat default entry points inside a fully staged networkless tool sandbox.
Replaying an untrusted research program is NOT a test of its mathematical assertions.
"""
import sys,os,secrets,subprocess as sp,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
def main():
 from shlex import quote
 d=Path(sys.argv[1]).resolve(strict=True)
 papers=d/'compute/papers/replay-corpus'
 if not papers.exists():
  import shutil
  shutil.copytree(d/'corpus/common',papers)
 from materialize import tree
 cfg=load(base/'freeze.json')
 need(tree(papers)==cfg['papers'],'papers')
 for path,h in cfg['files'].items():
  if path.startswith('tools/'):need(digest((d/path).read_bytes())==h,'tools')
 src=load(study/'sources.json.gz')
 keys=load(study/'verdicts.json')
 cases=load(study/'replays.json')
 n=0
 for r in cases:
  k,j,f=r['k'],r['j'],r['f']
  if len(sys.argv)>2 and not (set(sys.argv[2:]) & {r['id'],k,keys[k]['tag']}):continue
  w=d/'compute/work'/('repeat-'+secrets.token_hex(12));w.mkdir()
  for a,h in src['dirs'][k][j-1].items():
   if Path(a).suffix.lower()not in ['.md','.py','.c','.cpp','.cc','.h','.hpp','.txt','.csv','.dat','.json','.inc','.tsv','.sh']:continue
   need(not Path(a).is_absolute() and '..'not in Path(a).parts,'path')
   b=src['objects'][h].encode();need(digest(b)==h,'content')
   p=w/a;p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(b)
  need(re.fullmatch('[A-Za-z_0-9][A-Za-z_0-9./+-]*',f) and '..'not in Path(f).parts and digest((w/f).read_bytes())==r['h'],'entry')
  cc='gcc -std=gnu17' if f.endswith('.c')else 'g++ -std=gnu++20'
  c='python3 -B '+quote(f)if f.endswith('.py')else cc+' -O3 '+quote(f)+' -o /tmp/replay -lm && /tmp/replay'
  need(c==r['command'],'replay')
  p=sp.run(['prlimit','--as='+str(24*1024**3),'--','/usr/bin/python3','-I',d/'tools/isolated_compute.py','--work',w,'--papers',papers,'--timeout','95','--','/bin/bash','--noprofile','--norc','-c',c],capture_output=True,cwd=d,timeout=150)
  print(json.dumps(dict(id=r['id'],key=k,file=f,code=p.returncode,stdout=digest(p.stdout),stderr=digest(p.stderr),matches=[p.returncode,digest(p.stdout),digest(p.stderr)]==[r['code'],r['stdout'],r['stderr']])),flush=True)
  n+=1
 need(n>0,'no selection')
if __name__=='__main__':main()
