from pathlib import Path
import os,json,sys,subprocess as sp
env=json.load(open(sys.argv[1]));proof=Path(sys.argv[2]).resolve();root=Path(sys.argv[3]).resolve()
libs=[str(proof/'objects')]+[row['library'] for row in env['generic_dependencies']]
run=sp.run([env['compiler'],'-j1','Solution.lean'],env={'PATH':'/usr/bin:/bin','LEAN_PATH':os.pathsep.join(libs)},cwd=root/'Solutions/LCMSourcePV.v1',stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
print(run.stdout)
if run.returncode or "Lcm.v1.challenge_lcmUpto_not_highlyAbundant' depends on axioms: [propext, Classical.choice, Quot.sound]" not in ' '.join(run.stdout.split()):raise ValueError('LCM node type or axioms')
