from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'tools'))
from experiment import *
import shlex,re
LOG=ROOT/'receipts/replay'
def build(key):
 q=R/key;seal=read(q/'seal.json')
 d=LOG/key;d.mkdir()
 a=read(q/'entry.json')['arm'];view=a if a!='NL' else 'NL'
 files=seal['files'];targets=[v for v in files if v.endswith('.lean') and '/'not in v]
 outputs=[]
 for i,name in enumerate(targets):
  w='rerun'+secrets.token_hex(10);p=ROOT/'compute/work'/w;p.mkdir()
  for f,h in files.items():
   if not f.endswith(('.lean','.txt','.csv','.json')):continue
   dest=p/f;require(dest.resolve().is_relative_to(p),'unsafe')
   dest.parent.mkdir(parents=True,exist_ok=True)
   shutil.copyfile(q/'objects'/h,dest);require(hashfile(dest)==h,'hash')
  t=time.monotonic()
  cmd='export LEAN_PATH=/work:$LEAN_PATH; lean -j2 -o /work/out.olean -- '+shlex.quote(name)
  v=sp.run([ROOT/'offline.sh',w,view,cmd],capture_output=True)
  out=v.stdout+v.stderr;(d/f'{i}.log').write_bytes(out)
  ok=(p/'out.olean').exists() and v.returncode==0
  findings=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out.decode(errors='replace'))
  entry=dict(name=name,source=files[name],dir=w,seconds=time.monotonic()-t,rc=v.returncode,object=hashfile(p/'out.olean')if ok else None,log=sha(out),axioms=findings,warning=bool(re.search(rb'uses .sorry.|sorryAx|native_decide|ofReduceBool',out)))
  outputs.append(entry)
  print(utc(),key,name,ok,len(findings),flush=True)
 save(d/'result.json',outputs)
def main():
 LOG.mkdir(exist_ok=True)
 work={}
 with concurrent.futures.ThreadPoolExecutor(4)as ex:
  while True:
   for p in sorted(R.glob('*/seal.json')):
    k=p.parent.name
    if k.startswith('j') or (LOG/k).exists() or k in work:continue
    work[k]=ex.submit(build,k)
   for f in work.values():
    if f.done():f.result()
   if (ROOT/'records/research-done.json').exists() and all(f.done()for f in work.values()):break
   time.sleep(8)
if __name__=='__main__':main()
