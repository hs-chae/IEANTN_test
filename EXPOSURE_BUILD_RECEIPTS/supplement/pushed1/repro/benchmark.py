"""Post-ranking timing control. Compile the two submitted programs and repeat the same production range."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from mesh import *
def bench(staged):
 cfg=load(base/'freeze.json');z=load(study/'mesh.json')
 for f in ['tools/bwrap','tools/isolated_compute.py']:need(sha(staged/f)==cfg['files'][f],f)
 w=staged/'compute/work'/secrets.token_hex(12);w.mkdir()
 print('Timing scratch',w.name,flush=True,file=sys.stderr)
 for f in ('sieve.cu','fast.cu'):
  source=base/'diagnostics/unit'/f
  need(z['sources'][f]==sha(source),'source')
  shutil.copyfile(source,w/f)
 def invoke(cmd):
  args=['/usr/bin/python3','-I',staged/'tools/isolated_compute.py','--work',w,'--timeout','300','--','/bin/bash','--noprofile','--norc','-c','#gpu\nset -eo pipefail\n'+cmd]
  r=sp.run(args,capture_output=True,timeout=1500)
  if r.returncode:raise ValueError(r.stderr[-500:])
  return r.stdout.decode(),r.stderr.decode()
 invoke('nvcc -arch=sm_90 -O3 sieve.cu -o sieve; nvcc -arch=sm_90 -O3 fast.cu -o fast')
 runs=[]
 for item in ('sieve','fast','fast','sieve','sieve','fast'):
  cmd="TIMEFORMAT='elapsed=%3R'; time ./"+item+' 274877906944 2199023255552 4096 trial'
  stdout,stderr=invoke(cmd)
  file=w/'trial'
  need(stdout=='69450305264\n' and file.stat().st_size==z['counts']['b']['size'] and sha(file)==z['counts']['b']['sha256'],'counts')
  seconds=re.fullmatch(r'elapsed=(\d+\.\d+)\n',stderr)
  need(seconds is not None and float(seconds[1])>0,'timer '+stderr)
  runs.append(dict(program=item,command=cmd,seconds=float(seconds[1]),sha256=z['counts']['b']['sha256'],sum=int(stdout)))
  print(item,seconds[1],flush=True,file=sys.stderr)
  file.unlink()
 print(json.dumps(runs,indent=2))
if __name__=='__main__':bench(Path(sys.argv[1]).resolve(strict=True))
