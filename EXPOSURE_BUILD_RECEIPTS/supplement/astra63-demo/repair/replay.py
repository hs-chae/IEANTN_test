from pathlib import Path
import sys,secrets,subprocess as sp,shutil,json,hashlib
base=Path(__file__).resolve().parents[1]
root=Path(sys.argv[1]).resolve()
pins=json.loads((base/'freeze.json').read_bytes())['frozen_files']
for f in ['tools/bwrap','tools/isolated_compute.py']:
 if hashlib.sha256((root/f).read_bytes()).hexdigest()!=pins[f]:raise ValueError(f)
work=root/'compute/work'/('limit'+secrets.token_hex(12))
work.mkdir()
sp.run([sys.executable,'-IB',base/'repair/generate.py',work/'Repair.lean'],check=True)
if (work/'Repair.lean').read_bytes()!=(base/'repair/Repair.lean').read_bytes():raise ValueError('different generation')
src=base/'study/artifacts/P1-R-b-prose-0/Stability.lean'
origin=json.loads((base/'consumers/P1-R-b-prose-0/origin.json').read_bytes())
if hashlib.sha256(src.read_bytes()).hexdigest()!=origin['sha256']:raise ValueError('identity')
shutil.copyfile(src,work/'Participant.lean')
r=sp.run(['/usr/bin/python3','-I',root/'tools/isolated_compute.py','--work',work,'--timeout','1200','--','/bin/bash','--noprofile','--norc','-c','export LEAN_PATH=/work:$LEAN_PATH; lean -j2 -o Participant.olean Participant.lean && lean -j2 -o Repair.olean Repair.lean'],capture_output=True)
v=r.stdout+r.stderr
if r.returncode or any(v.decode().splitlines().count("'Boundary."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]")!=1 for n in ['exact_scale','positive_tail','equality_case'])or b'sorry'in v:raise ValueError(v[-680:])
print('Passed three boundary checks',hashlib.sha256(v).hexdigest())
