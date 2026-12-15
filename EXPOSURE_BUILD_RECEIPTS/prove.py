"""Rebuild one or more module roots offline, in a new /work output. Example in GUIDE.md."""
import argparse,os,json,re,hashlib,subprocess as sp,time
from pathlib import Path
def need(ok,msg):
 if not ok:raise ValueError(msg)
def run():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--root',action='append',required=True,type=Path)
 p.add_argument('--out',type=Path,required=True)
 p.add_argument('--lean',default='lean')
 p.add_argument('targets',nargs='+')
 a=p.parse_args()
 a.out=a.out.resolve()
 a.out.mkdir(exist_ok=False,parents=True)
 env=dict(os.environ,LEAN_PATH=str(a.out)+os.pathsep+os.environ['LEAN_PATH'])
 src=[r.resolve(strict=True)for r in a.root];seen=set();records={}
 sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 def visit(k):
  if k in records:return
  parts=k.split('.')
  if parts[0] in ('Mathlib','Batteries','Aesop','ProofWidgets','Qq','Plausible','Lean','Init','Std','Lake','ImportGraph','LeanSearchClient'):return
  need(k not in seen and all(re.fullmatch(r"[\w']+",x) for x in parts),('invalid or cyclic',k))
  seen.add(k)
  rel=Path(*parts).with_suffix('.lean')
  roots=[r for r in src if (r/rel).is_file()]
  need(roots and len({sha(r/rel)for r in roots})==1,('missing or ambiguous',k,roots))
  r=roots[0];f=r/rel
  imports=re.findall(r"(?m)^(?:(?:public|private|meta) +)*import +([\w.']+)",f.read_text())
  for x in imports:visit(x)
  obj=a.out/rel.with_suffix('.olean');obj.parent.mkdir(parents=True,exist_ok=True)
  log=a.out/(k+'.txt');t=time.monotonic()
  with log.open('wb')as o:v=sp.run([a.lean,'-j2','-R',r,f,'-o',obj],cwd=r,env=env,stdout=o,stderr=sp.STDOUT)
  if v.returncode or not obj.is_file():
   print(log.read_text(errors='replace')[-2100:],flush=True);raise RuntimeError(k)
  records[k]=dict(source=sha(f),output=sha(obj),log=sha(log),imports=imports,seconds=time.monotonic()-t,admit_warning='declaration uses '+chr(96)+'sorry'+chr(96) in log.read_text())
  (a.out/'progress.json').write_text(json.dumps(records,indent=1)+'\n')
  print(k,flush=True)
 for target in a.targets:visit(target)
 (a.out/'compiled.json').write_text(json.dumps(dict(roots=a.targets,modules=records,scope='Compilation only. Inspect inherited premises with #print axioms.'),indent=1)+'\n')
if __name__=='__main__':run()
