"""Construct the subsets from the approved original-target full export."""
from pathlib import Path
import shutil,sys,json,hashlib,re
base=Path(sys.argv[1])
full=base/'full'
def copy(t,rel):
 f=full/rel; d=t/rel;d.parent.mkdir(parents=True,exist_ok=True)
 if f.is_dir():shutil.copytree(f,d)
 else:shutil.copy2(f,d)
prose=base/'prose';prose.mkdir()
shutil.copyfile(Path(__file__).with_name('prose.md'),prose/'GUIDE.md')
formal=base/'formal';formal.mkdir()
for s in ['IEANTN','conclusions.json','LICENSE','tools/prove.py','tools/navigate.py','lean-toolchain','IEANTN.lean']:
 copy(formal,s)
for s in ['Lcm.v1','Lcm.v2','Lcm.v3','Lcm.v4','Lcm.v5','Lcm.v6','DudekPlatt.v2','DudekPlatt.v3','DudekPlatt.v4','DudekPlattNumerics.v4','Chebyshev.v1','RosserSchoenfeld1962.v1']:
 copy(formal,'Solutions/'+s)
guide=(full/'GUIDE.md').read_text().split('## Numerical work')[0].replace(' and programs','').replace('The graph, node statements, solution files','The graph, node statements and selected solution files')
(formal/'GUIDE.md').write_text(guide)
for f in formal.rglob('*'):
 if f.is_file() and (f.suffix not in ['.lean','.toml','.json','.md','.py',''] or (f.suffix=='.lean' and re.search(r'^(?:.*\bimport\s+.*(?:SourcePV|PVCore|VerifiedExecution)|.*\b(?:def|structure|inductive)\s+\S*(?:AcceptedSource|checkedSource|ProgramAST|RestrictedC))',f.read_text(),re.M|re.I))):
  raise ValueError(f)
# Target ablations. Entire substitute proof copies removed, not importing unfinished stubs.
for variant in ['noL','noR','flat']:
 d=base/variant;shutil.copytree(formal,d)
 if variant=='flat':
  for s in ['conclusions.json','tools/navigate.py']:(d/s).unlink()
  (d/'GUIDE.md').write_text('# Offline mathematical library\n\nNode statements and selected solutions are research inputs.\n\n## Check a Lean source'+guide.split('## Check a Lean source')[1])
 else:
  for s in (['Lcm.v1','Lcm.v2'] if variant=='noL' else ['DudekPlatt.v3']):
   shutil.rmtree(d/'Solutions'/s)
for d in sorted(base.iterdir()):
 files=[p for p in d.rglob('*') if p.is_file()]
 print(d.name,len(files),sum(p.suffix=='.lean' for p in files),sum(p.suffix in ('.c','.cpp','.cc','.cu') for p in files))
