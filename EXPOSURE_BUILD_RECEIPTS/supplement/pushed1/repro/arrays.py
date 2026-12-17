"""Repeat the remaining large arrays in isolated workdirs and check exact hashes."""
from pathlib import Path
import sys,subprocess,secrets,time,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
cases={
 'W4-NL-0':(['counts'],['g++ -O3 -march=native -fopenmp count.cpp && OMP_NUM_THREADS=4 ./a.out','g++ -O3 -march=native -ffp-contract=off check.cpp && ./a.out']),
 'R3-NL-1':(['p0','p1'],['g++ -O3 -march=native -fopenmp wheel.cpp -o wheel && OMP_NUM_THREADS=4 ./wheel 0 4000 >p0','OMP_NUM_THREADS=4 ./wheel 4000 130000 >p1','g++ -O3 span.cpp -o span && cat p0 p1 | ./span']),
 'W5-full-0':(['part'+str(i)for i in range(8)],['g++ -O3 -march=native -fopenmp span.cpp -o span']+['OMP_NUM_THREADS=4 ./span '+str(i) for i in range(8)]+['OMP_NUM_THREADS=4 ./span']),
 'R6-NL-0':(['bins'],['#gpu\nnvcc -arch=sm_90 -O3 sieve.cu && ./a.out','g++ -O3 ray.cpp && ./a.out','g++ -O3 plus.cpp && ./a.out']),
 'W2-full-1':(['tbl','lo','hi'],['#gpu\nnvcc -O3 -arch=sm_90 table.cu -o table && ./table >tbl','#gpu\nnvcc -O3 -arch=sm_90 extra.cu -o extra && ./extra >lo','#gpu\n./extra high >hi','g++ -O3 -ffp-contract=off ray.cpp -o ray && ./ray <tbl','g++ -O3 -ffp-contract=off more.cpp -o more && cat lo hi | ./more'])}
def sha(f):
 with open(f,'rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def run(staged,k):
 cfg=load(base/'freeze.json');p=load(study/'sources.json.gz');record=load(study/'arrayhashes.json')[k]
 for f in ['tools/bwrap','tools/isolated_compute.py']:need(sha(staged/f)==cfg['files'][f],f)
 w=staged/'compute/work'/secrets.token_hex(12);w.mkdir()
 print(k,w.name,file=sys.stderr,flush=True)
 for name,h in p['dirs'][k][3].items():
  if name.endswith(('.cpp','.cu')):
   need(Path(name).name==name,'name')
   b=p['objects'][h].encode();need(digest(b)==h,'source')
   (w/name).write_bytes(b)
 names,cmds=cases[k];log=[]
 for cmd in cmds:
  dev=cmd.startswith('#gpu\n')
  line=('#gpu\n'if dev else '')+'set -eo pipefail\n'+cmd.removeprefix('#gpu\n')
  args=['/usr/bin/python3','-I',staged/'tools/isolated_compute.py','--work',w,'--timeout','300','--','/bin/bash','--noprofile','--norc','-c',line]
  now=time.monotonic();r=subprocess.run(args,capture_output=True,timeout=1500)
  print(k,cmd,round(time.monotonic()-now,3),r.returncode,r.stdout[:90],file=sys.stderr,flush=True)
  if r.returncode:raise ValueError(r.stderr[-360:])
  log.append(dict(command=cmd,stdout=digest(r.stdout)))
 got={f:sha(w/f)for f in names}
 need(got==record,'array mismatch '+k)
 return dict(arrays=got,commands=log)
if __name__=='__main__':
 stage=Path(sys.argv[1]).resolve(strict=True);ks=sys.argv[2:]or list(cases)
 out={k:run(stage,k)for k in ks}
 f=study/'arrays.json'
 if f.exists():
  old=load(f);need(out=={k:old[k]for k in ks},'consumer stdout mismatch')
 print(json.dumps(out,indent=2,sort_keys=True))
