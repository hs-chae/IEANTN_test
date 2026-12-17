"""Reconstruct the four GPU count files and independently verify the real unit interval."""
import sys,time,subprocess as sp,secrets,shutil,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
def sha(p):
 with open(p,'rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def run(staged):
 pin=load(base/'freeze.json');s=base/'diagnostics/unit'
 for f in ['tools/bwrap','tools/isolated_compute.py']:need(sha(staged/f)==pin['files'][f],f)
 k=secrets.token_hex(12)
 w=staged/'compute/work'/k;w.mkdir()
 print('private reproduction directory',w.name,flush=True)
 for f in s.iterdir():
  if f.suffix in ['.cu','.cpp']:shutil.copyfile(f,w/f.name)
 metrics=[];files={}
 def invoke(cmd,accelerator=False):
  q=('#gpu\n'if accelerator else '')+'set -eo pipefail\n'+cmd
  args=['/usr/bin/python3','-I',staged/'tools/isolated_compute.py','--work',w,'--timeout','300','--','/bin/bash','--noprofile','--norc','-c',q]
  now=time.monotonic()
  r=sp.run(args,capture_output=True,timeout=1500)
  seconds=round(time.monotonic()-now,3)
  print(cmd,seconds,r.returncode,r.stdout.decode()[:410],flush=True)
  if r.returncode:raise ValueError(r.stderr[-500:])
  metrics.append(dict(command=q,stdout=r.stdout.decode(),stderr=digest(r.stderr),seconds=seconds))
  return r.stdout.decode()
 invoke('nvcc -arch=sm_90 -O3 sieve.cu -o sieve; nvcc -arch=sm_90 -O3 fast.cu -o fast',True)
 for left,right,width,exe,file,count in [(0,1<<38,512,'sieve','a',10866266172),(1<<38,1<<41,4096,'fast','b',69450305264),(1<<41,6<<41,32768,'fast','c',371942792193),(6<<41,10<<41,32768,'fast','d',288517969802)]:
  raw=invoke(f'./{exe} {left} {right} {width} {file}',True)
  need(raw==str(count)+'\n' and (w/file).stat().st_size==(right-left)//width*2,file)
  files[file]=dict(size=(w/file).stat().st_size,sha256=sha(w/file))
 out=invoke('g++ -O3 -std=c++17 -Wall -Werror -fopenmp directed.cpp -o directed; OMP_NUM_THREADS=10 ./directed')
 need(out.split()[0:2]==['331318235738','21990232555520']and out.split()[-1]=='0','whole range')
 original=invoke('g++ -O3 verify.cpp -o verify; ./verify')
 need('1 331318235737 13001277871 4978637261'in original and '0 38358837682 1644673232 632207037'in original,'events')
 x=dict(sources={f.name:sha(f)for f in s.iterdir()if f.suffix in ['.cu','.cpp']},counts=files,runs=metrics)
 f=study/'mesh.json'
 if f.exists():
  y=load(f)
  for obj in [x,y]:
   for r in obj['runs']:r.pop('seconds');r.pop('stderr')
  need(x==y,'unmatched rerun')
  print('Mesh files and numerical results match')
 else:print('JSON'+json.dumps(x,sort_keys=True))
if __name__=='__main__':run(Path(sys.argv[1]).resolve(strict=True))
