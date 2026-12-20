"""Supplemental replay for long scripts. Regenerate files in fresh sandboxes. Parallelize independent submitted blocks."""
from pathlib import Path
import sys,os,time,stat,subprocess as sp,secrets
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import *
def schedule(a):
 if a=='9670a550':
  return '''set -eu
export OMP_NUM_THREADS=3
pids=""
for j in 0 1 2 3 4 5;do
 mkdir "block$j"
 cp slab *.cpp generate "block$j"
 (cd "block$j"; sh generate; sh slab $((65536+16384*j)) 2>result; cp result "../extra$j") &
 pids="$pids $!"
done
sed '/^sh generate/,$d' check.sh | sh -eu
for n in $pids;do wait "$n"; done
sed -n '/^python3 ref.py/,$p' check.sh | sh -eu
'''
 if a=='6ca7cb7e':
  return '''set -eu
export OMP_NUM_THREADS=3
pids=""
for j in $(seq 1 11);do
 mkdir "block$j"
 cp *.cpp *.h chunk far try checkmore.sh checkfar.sh "block$j"
 (cd "block$j"; if [ "$j" -le 5 ]; then sed -n "$((j+1))p" checkmore.sh | bash -eo pipefail; else sed -n "$((j-4))p" checkfar.sh | bash -eo pipefail; fi; test -s "c$j"; cp "c$j" ..; if [ "$j" = 5 ];then tail -n 3 checkmore.sh | bash -e; fi) &
 pids="$pids $!"
 if [ "$j" = 6 ];then for n in $pids;do wait "$n";done; pids=""; fi
done
sed '/^bash checkmore.sh/d; /^bash checkfar.sh/d; /^python3 seal3.py/,$d' check.sh | bash -e
for n in $pids; do wait "$n";done
sed -n '/^python3 seal3.py/,$p' check.sh | sed '/^bash checkfar.sh/d' | bash -e
'''
 if a=='fb1a6abe':return 'bash check.sh'
 raise ValueError('unknown')
def run(root,a,log):
 prepare(root)
 z=load(study/'masked.json.gz');d=get(z,a,4)
 key='long-'+a+'-'+secrets.token_hex(6);w=root/'compute/work'/key;w.mkdir()
 for n,b in d.items():
  f=Path(n);need(not f.is_absolute()and '..'not in f.parts and str(f)==n,'path');p=w/f;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 start=time.time();cpus=sorted(os.sched_getaffinity(0))
 need(not log.exists(),'fresh destination')
 rec=dict(alias=a,work=key,start=start,cpus=cpus,cmd=schedule(a),sources={n:digest(b)for n,b in d.items()})
 save(log.with_suffix('.pending'),rec)
 r=sp.run(['prlimit','--as='+str(48*1024**3),'--','/usr/bin/python3','-I',root/'tools/isolated_compute.py','--work',w,'--papers',root/'compute/papers/replay','--timeout','8400','--','/bin/bash','--noprofile','--norc','-c',rec['cmd']],capture_output=True,timeout=8700)
 rec.update(seconds=time.time()-start,code=r.returncode,stdout=digest(r.stdout),stderr=digest(r.stderr),out=r.stdout[-6000:].decode(errors='replace'),err=r.stderr[-2000:].decode(errors='replace'),artifacts={f.name:digest(f.read_bytes())for f in w.iterdir()if stat.S_ISREG(f.lstat().st_mode)and f.stat().st_size<128*1024**2})
 save(log,rec);log.with_suffix('.pending').unlink()
 print(a,r.returncode,rec['seconds'])
 need(r.returncode==0,'nonzero exit')
if __name__=='__main__':run(Path(sys.argv[1]).resolve(),sys.argv[2],Path(sys.argv[3]))
