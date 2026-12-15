"""Run from a clean clone with lake exe cache get completed. Each stage has fresh outputs."""
from pathlib import Path
import argparse,json,shutil,subprocess as sp,sys,os,hashlib
HERE=Path(__file__).resolve().parent
def need(v,k):
 if not v:raise ValueError(k)
def phys(src,dst):
 data=json.loads(src.read_text())
 for q in data['generic_dependencies']:
  for field in ['path','library']:q[field]=str(Path(q[field]).resolve(strict=not (field=='library' and q['name']=='Cli')))
 with dst.open('x') as f:json.dump(data,f,indent=2);f.write('\n')
def main():
 parser=argparse.ArgumentParser(allow_abbrev=False)
 parser.add_argument('network',type=Path)
 parser.add_argument('work',type=Path)
 parser.add_argument('stage',choices=['init','lcm','primary','ram-init','packed','analytic','ports','vector','graph'])
 parser.add_argument('--cpus',help='comma-separated permitted CPU numbers')
 parser.add_argument('--jobs',type=int,default=6)
 args=parser.parse_args();n=args.network.resolve();w=args.work.resolve()
 need(not w.is_relative_to(n) and (n/'IEANTN').is_dir(),'use scratch outside checkout')
 if args.stage=='init':w.mkdir(exist_ok=False,parents=True)
 need(w.is_dir(),'initialise scratch first')
 tool=Path(sp.check_output(['elan','which','lean'],text=True,cwd=n).strip()).parents[1]
 need(hashlib.sha256((tool/'bin/lean').read_bytes()).hexdigest()=='e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550','compiler')
 libs=n/'.lake/packages';math=libs/'mathlib'
 need(sp.check_output(['git','rev-parse','HEAD'],text=True,cwd=math).strip()=='71a80585ee495fc24472fd0eaffc89d94e4fd8d6','generic pin')
 def run(*cmd,cwd=n):
  print('RUN',str(cwd),*[str(x) for x in cmd],flush=True)
  sp.run([str(x) for x in cmd],cwd=cwd,check=True,env=dict(os.environ,LEAN_NUM_THREADS=str(args.jobs)))
 def py(*cmd,cwd=n):run(sys.executable,'-B',*cmd,cwd=cwd)
 def put(p,obj):
  with p.open('x') as f:json.dump(obj,f,indent=2);f.write('\n')
 if args.cpus:os.sched_setaffinity(0,{int(x) for x in args.cpus.split(',')})
 cpus=sorted(os.sched_getaffinity(0))
 need(1<=args.jobs<=len(cpus),'available CPUs')
 selected=','.join(map(str,cpus[:args.jobs]))
 L=n/'Solutions/LCMSourcePV.v1';src=w/'lcm-sources';adaptive=src/'adaptive/source-only-v1'
 E=w/'ENV8-physical.json';P=w/'ENV9-physical.json'
 ram=w/'ram-repo';app=Path('Solutions/RamanujanSourcePV.v1');R=ram/app
 if args.stage=='init':
  py(L/'unpack_sources.py','--out',src)
  ml=math/'.lake/packages';ml.mkdir(exist_ok=True,parents=True)
  for row in json.load(open(n/'lake-manifest.json'))['packages']:
   name=row['name']
   if name=='mathlib':continue
   dep=libs/name;target=ml/name
   if not target.exists():target.symlink_to(dep.resolve(strict=True),target_is_directory=True)
   need(sp.check_output(['git','rev-parse','HEAD'],cwd=target,text=True).strip()==row['rev'],name)
  for kind,en in [('witness',E),('primecover',P)]:
   temp=en.with_name(en.name.replace('-physical',''))
   py(adaptive/'prepare_environment.py','--toolchain',tool,'--mathlib',math,'--component',kind,'--out',temp)
   phys(temp,en)
 if args.stage=='lcm':
  for c,caps,env,j in [('primecover','source-only-v2',P,8),('witness','source-only-final-v1',E,14)]:
   py(L/'reproduction/run_isolated_component.py','--component',c,'--capsule',src/c/caps,'--environment',env,'--out',w/('lcm-'+c+'2'),'--jobs',min(args.jobs,j))
  py(HERE/'lcm_node.py',E,w/'lcm-witness2/work/proof',n)
  py(adaptive/'reproduce.py','--environment',w/'ENV8.json','--out',w/'lcm-adaptive1','--jobs',min(12,args.jobs))
  py(src/'audit/full-scope-source-only-v1/reproduce.py','--environment',E,'--out',w/'lcm-ext1','--jobs',min(8,args.jobs))
 if args.stage=='primary':
  py(src/'audit/full-scope-source-only-v1/reproduce_primary.py','--environment',E,'--adaptive',w/'lcm-adaptive1/namespace/work/results','--primecover',w/'lcm-primecover2/work/proof','--witness',w/'lcm-witness2/work/proof','--out',w/'lcm-primary1')
 if args.stage=='ram-init':
  ram.mkdir()
  for nm in ['lean-toolchain','lakefile.toml','lake-manifest.json']:shutil.copyfile(n/nm,ram/nm)
  names=json.load(open(n/app/'evidence/coupled-analytic-1250-v1/SOURCE_LOCK.json'))['source_roots']
  for nm in ['IEANTN']+[x for x in names if x!='.']:
   shutil.copytree(n/nm,ram/nm,ignore=shutil.ignore_patterns('.lake','.git','*.olean','__pycache__'))
  (ram/'.lake').mkdir();(ram/'.lake/packages').symlink_to(libs.resolve(),target_is_directory=True)
  py('scripts/bootstrap_context.py','--out',w/'ram-context-init.json',cwd=R)
  c=json.load(open(w/'ram-context-init.json'));c['new_application_object_root']=str(w/'objects')
  put(w/'ram-context.json',c);shutil.copyfile(w/'ram-context.json',R/'BUILD_CONTEXT.json')
 if args.stage in ['packed','analytic']:
  need(args.jobs<=6,'maximum six parallel workers under this recipe')
  a=['--context',w/'ram-context.json','--jobs',args.jobs,'--cpus',selected]
  if args.stage=='packed':
   py('scripts/reproduce_packed_million.py',*a,'--out',w/'ram-packed1','--bound-result',cwd=R)
  else:
   py('scripts/reproduce_coupled_analytic.py',*a,'--out',w/'ram-coupled1','--memory-gib',40,'--aggregate-gib',240,'--host-reserve-gib',512,cwd=R)
 if args.stage=='ports':
  for sub,targets in [('QRHGlobalIntervals.v1',[]),('Table4Evolution.v1',[]),('RamanujanGap.v7',['Solution','RamanujanGapReplay']),('RamanujanNumerics.v3',['Solution'])]:
   run('lake','build',*targets,cwd=n/'Solutions'/sub)
  run('lake','env','lean',HERE/'GapAudit.lean',cwd=n/'Solutions/RamanujanGap.v7')
  py(HERE/'check_budget.py',n)
 if args.stage=='vector':
  v=w/'vector';py(HERE/'materialize_vector.py',n,v)
  run(sys.executable,'-I','-B',v/'prepare_environment.py','--toolchain',tool,'--mathlib',math,'--packages',libs,'--out',w/'vector-env.json')
  run(sys.executable,'-I','-B',v/'reproduce.py','--environment',w/'vector-env.json','--out',w/'vector-replay1','--jobs',min(4,args.jobs))
 if args.stage=='graph':
  py('scripts/ieantn.py','gen-challenges');py('scripts/ieantn.py','fingerprint');py('scripts/ieantn.py','check')
if __name__=='__main__':main()
