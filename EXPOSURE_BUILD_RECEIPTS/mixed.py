"""Retain general computations and remove later strong target deductions in mixed sources."""
from pathlib import Path
import sys,hashlib,shutil,json,subprocess as sp,re,os,tomllib
def sha(b):return hashlib.sha256(b).hexdigest()
def need(v,k):
 if not v:raise ValueError(k)
def edit(n,rel,b):
 v=b.decode()
 def change(a,c=''):
  nonlocal v
  need(v.count(a)==1,('edit',a));v=v.replace(a,c)
 def drop(a,c):
  nonlocal v
  need(v.count(a)==1 and c in v.split(a)[1],('slice',a))
  v=v[:v.index(a)]+v[v.index(c,v.index(a)):]
 if rel=='QRHPropagation.v1/Applications.lean':
  drop('/-- The repaired existing Dudek--Platt criterion','end QRHPropagation')
 elif rel=='QRHPropagation.v1/MaximumReplay.lean':
  change('import IEANTN.Nodes.DudekPlatt.v5.Conclusions\n')
  drop('/-! Replay the new Ramanujan route','theorem QRHMaxReplay.arithmetic')
  change(' ∧ DudekPlatt.v5.ramanujan_401')
  change('(fun _ hx ↦ QRHPropagation.pi_expansion hpsi hx),\n    QRHPropagation.ramanujan hpsi DudekPlatt.v3.challenge_criterion⟩','(fun _ hx ↦ QRHPropagation.pi_expansion hpsi hx)⟩')
 elif rel=='QRHPropagation.v2/RamanujanPhase2.lean':
  drop('theorem ramanujan_phase2','end QRHPhase2');rel=rel.replace('RamanujanPhase2','PiExpansionPhase2')
 elif rel=='QRHPropagation.v2/lakefile.toml':
  need(v.count('RamanujanPhase2')==2,rel);v=v.replace('RamanujanPhase2','PiExpansionPhase2')
 elif rel=='QRHPropagation.v2/Phase2Solution.lean':
  change('import IEANTN.Nodes.DudekPlatt.v6.Conclusions\n')
  change('import RamanujanPhase2','import PiExpansionPhase2')
  drop('theorem DudekPlatt.v6.challenge_ramanujan_145','theorem BKLNW.v4.challenge_table8_phase2')
 elif rel=='QRHPropagation.v2/Phase2Replay.lean':
  change('DudekPlatt.v6.ramanujan_145 ∧ ')
  change('    QRHPhase2.ramanujan_phase2 hpsi DudekPlatt.v3.challenge_criterion,\n')
 elif rel=='E1NPlus.v1/E1NPlus/Downstream.lean':
  change('import ForwardRamanujanUpdate.Assembly','import IEANTN.Nodes.QRHCH2.v5.Conclusions')
  drop('/-- The old Ramanujan consumer','theorem refined_psi')
  drop('theorem ramanujan :','end\n#print axioms refined_psi')
  change('#print axioms ramanujan\n')
 elif rel=='E1NPlus.v1/Actual/E1FinalActual.lean':
  drop(' theorem ramanujan:','end\nsection');change('#print axioms ramanujan\n')
 elif rel=='Table4Evolution.v1/scripts/generate.py':
  change('ROOT / "Solutions/RamanujanNumerics.v1/generate.py"','HERE / "binary64_literals.py"')
 elif rel=='ProgramVerification/lakefile.toml':
  change('["PVCore", "PVRamanujan"]','["PVCore"]')
  drop('# ForwardRamanujan.Math','[[lean_lib]]')
  change('\n[[lean_lib]]\nname = "PVRamanujan"\n')
 elif rel in ['ProgramVerification/lake-manifest.json','Table4Evolution.v1/lake-manifest.json']:
  cfg=json.loads(v);old=cfg['packages']
  cfg['packages']=[r for r in old if r['name']!='solution_RamanujanNumerics_v1']
  need(len(cfg['packages'])==len(old)-1,rel)
  for r in cfg['packages']:
   if 'dir'in r:r['dir']=r['dir'].replace('../RamanujanNumerics.v1/../','../')
  v=json.dumps(cfg,indent=2)+'\n';need('Ramanujan'not in v,rel)
 elif rel=='ProgramVerification/PVCore/Source.lean':
  drop('Three IEANTN numerical providers',chr(96)+'Program'+chr(96)+' records')
 elif rel=='Table4Evolution.v1/Table4Evolution/PowerAgentA.lean':
  drop(', a decaying bound that the Ramanujan budget','-/')
 elif rel=='Table4Evolution.v1/Table4Evolution/PowerTransport.lean':
  drop(' A decaying output can feed the Ramanujan','-/')
 elif rel=='RHLimit.v1/integration/NetworkEvolution.lean':
  change('import LimitRamSolution\nimport OldRamFullSolution\n')
  drop('/-- Entire previous strongest profile','#print axioms')
  change('#print axioms ramanujan_full_source_evolution\n')
 elif rel=='RHOcticPush.v1/integration/PublicNetworkEvolution.lean':
  change('import RamanujanEvolution\n')
  drop('  RamanujanGap.v5.margin_607b','  PrimeKernelInputs.v3.octic_215')
  change('All26 newly proved canonical','The following canonical')
  drop('    (ht1 : Buthe.v1.table_1_interval_bounds)','(hp16 : Buthe2016')
  drop('  have transfer := RHPrimeCounting.v3.challenge_refined_transfer','  have ef := PrimeKernelInputs.v3')
  drop('box,ram,full,','efFixed,ef,');change('hp16 efFixed,ef,','hp16 box,efFixed,ef,')
  v=v.replace('allConclusions','generalConclusions').replace('all_registered_conclusions','general_registered_conclusions')

 return rel,v.encode()
def main():
 n,d,log=map(lambda p:Path(p).resolve(),sys.argv[1:4]);sol=n/'Solutions'
 roots=['QRHPropagation.v1','QRHPropagation.v2','DudekPlattNumerics.v5','DudekPlattNumerics.v6','Table4Evolution.v1']
 todo=roots.copy();seen=set();data=[]
 while todo:
  sub=todo.pop()
  if sub in seen:continue
  seen.add(sub);p=sol/sub/'lakefile.toml'
  if not p.is_file():continue
  for spec in tomllib.loads(p.read_text()).get('require',[]):
   if spec.get('path','') and spec['path']!='../..':
    new=(p.parent/spec['path']).resolve()
    if new.parent==sol and not new.name.startswith('Ramanujan'):todo.append(new.name)
 paths=sp.check_output(['git','-C',n,'ls-tree','-r','--name-only','a35c1ee8','Solutions/']).decode().splitlines()
 permitted=['E1NPlus.v1/E1NPlus/Downstream.lean','E1NPlus.v1/Actual/E1FinalActual.lean']
 for k in paths:
  rel=k[len('Solutions/'):]
  if rel.split('/')[0] not in seen and rel not in permitted:continue
  if not rel.endswith(('.lean','.toml','lake-manifest.json','lean-toolchain','.inc','.c','.cpp','.h','.cu','.py','.csv','.json','.txt')):continue
  if rel.startswith('ProgramVerification/PVRamanujan'):continue
  b=(n/k).read_bytes();dest,z=edit(n,rel,b)
  if dest!=rel or z!=b:data.append([rel,sha(b),dest,sha(z)])
  p=d/'Solutions'/dest;p.parent.mkdir(exist_ok=True,parents=True)
  if p.exists():need(p.read_bytes()==z,'collision '+dest)
  else:p.write_bytes(z)
 a=sol/'RamanujanNumerics.v1/generate.py';b=a.read_bytes();z=('\n'.join(b.decode().splitlines()[3:18])+'\n').encode()
 need(b'def create'not in z and all(i in z for i in (b'def literal',b'def upward')),'literal split')
 p=d/'Solutions/Table4Evolution.v1/scripts/binary64_literals.py';p.write_bytes(z)
 data.append([str(a.relative_to(sol)),sha(b),str(p.relative_to(d/'Solutions')),sha(z)])
 a=n/'scripts/native_assisted/pv_chunked.py';b=a.read_bytes();src=b.decode()
 z=(src[src.index("from __future__"):src.index("OUTDIR =")]+'\n'+src[src.index("def frozen_sum_text"):src.index("def table4(")]).rstrip().encode()+b'\n'
 p=d/a.relative_to(n);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(z)
 data.append(['../'+a.relative_to(n).as_posix(),sha(b),'../'+p.relative_to(d).as_posix(),sha(z)])
 log.write_text(json.dumps({'sources':data,'packages':sorted(seen)},indent=2)+'\n')
 print(len(data),sorted(seen),flush=True)
 for sub in seen:
  cache=d/'Solutions'/sub/'.lake';cache.mkdir(exist_ok=True)
  if not (cache/'packages').exists():(cache/'packages').symlink_to((n/'.lake/packages').resolve(strict=True),target_is_directory=True)
if __name__=='__main__':main()
