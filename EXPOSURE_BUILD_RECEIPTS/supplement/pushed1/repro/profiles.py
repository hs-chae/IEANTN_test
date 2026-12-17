"""Run original and instrumented searches only in fresh offline workdirs. Compare evidence by bytes."""
from pathlib import Path
import sys,gzip,secrets,subprocess as sp,shutil
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
def run(staged):
 pin=load(base/'freeze.json')
 for f in ['tools/bwrap','tools/isolated_compute.py']:need(digest((staged/f).read_bytes())==pin['files'][f],f)
 d=base/'diagnostics';z=d/'profile'
 for case,command in enumerate(['bash run.sh','bash run.sh','bash lift.sh /work/more.jsonl']):
  k=secrets.token_hex(12)
  w=staged/'compute/work'/k;w.mkdir()
  p=staged/'compute/papers'/k
  shutil.copytree(staged/'corpus/common',p)
  for f in (d if case==0 else z).iterdir():
   if f.is_file() and f.suffix in ('.cpp','.py','.sh'):shutil.copyfile(f,w/f.name)
  if case==2:shutil.copyfile(study/'more-divisors.jsonl',w/'more.jsonl')
  args=['/usr/bin/python3','-I',staged/'tools/isolated_compute.py','--work',w,'--papers',p,'--timeout','300','--','/bin/bash','--noprofile','--norc','-c',command]
  print('stage',case,k,flush=True)
  r=sp.run(args,capture_output=True,timeout=395)
  if r.returncode:raise ValueError((r.returncode,r.stderr[-320:]))
  if case==0:need(r.stdout==(d/'expected.txt').read_bytes(),'repair replay')
  if case==1:
   hashes=dict((f,h) for h,f in re.findall('^([0-9a-f]{64})  ([a-z]+)$',(z/'receipt.txt').read_text(),flags=re.M))
   need(set(hashes)=={'out','result','short','fails'},'hashes')
   for f,h in hashes.items():need(digest((w/f).read_bytes())==h,f)
  if case==2:need((w/'witnesses').read_bytes()==gzip.decompress((z/'witnesses.gz').read_bytes()),'witness identity')
 print('All three search replays passed')
if __name__=='__main__':run(Path(sys.argv[1]).resolve(strict=True))
