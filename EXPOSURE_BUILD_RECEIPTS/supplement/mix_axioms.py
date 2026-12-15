"""Direct checks of the changed consumer trees. Run after mixbuild.sh in the disposable projection."""
import json,hashlib,sys,subprocess,re,os,concurrent.futures
from pathlib import Path
def need(x,why):
 if not x:raise ValueError(why)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(root,out,log):
 out=out.resolve();root=root.resolve()/'Solutions'
 out.mkdir()
 operations=[('Lcm.v1','Solution'),('Lcm.v2','Solution'),('QRHPropagation.v1','PropagationSolution'),('QRHPropagation.v2','Phase2Solution'),('DudekPlattNumerics.v5','DDExpansionSolution'),('DudekPlattNumerics.v6','DudekPlattNumericsv6Phase2Solution'),('Table4Evolution.v1','Table4Evolution')]
 lines=log.read_text().splitlines()
 need([l.split()[1] for l in lines if l.startswith('REBUILD ')]==[a for a,b in operations],'commands')
 done=[l for l in lines if re.fullmatch(r'Build completed successfully \(\d+ jobs\)\.',l)]
 need(len(done)==7 and not any(l.startswith(('FAILED ','error:')) for l in lines),'combined build')
 printed=[l.split('depends on axioms: ')[1]for l in lines if 'depends on axioms: 'in l]
 def inspect(pair):
  package,entry=pair;base=root/package
  if entry=='Table4Evolution':
   declarations=[]
   for source in sorted((base/entry).glob('*Kernel*.lean')):
    data=source.read_text();ns,=re.findall(r'^namespace (\S+)',data,re.M)
    declarations+=[ns+'.'+k for k in re.findall('^theorem ([A-Za-z_0-9]+)',data,re.M)]
   need(len(declarations)==24,entry)
  elif package=='DudekPlattNumerics.v6':declarations=['DudekPlattNumerics.v6.challenge_pi_two_sided_144']
  else:declarations=re.findall(r'^theorem ([A-Za-z0-9._]+)',(base/(entry+'.lean')).read_text(),re.M)
  need(declarations and len(declarations)==len(set(declarations)),entry)
  target=out/(package+'.lean')
  target.write_text('import '+entry+'\n'+''.join(f'#check @{k}\n#print axioms {k}\n'for k in declarations))
  cp=subprocess.run(['lake','env','lean',str(target)],cwd=base,capture_output=True)
  output=out/(package+'.log')
  output.write_bytes(cp.stdout+cp.stderr)
  need(not cp.returncode,package)
  r=re.findall(r"'([A-Za-z0-9._]+)' depends on axioms:\s*\[([^\]]*)\]",cp.stdout.decode())
  names={k:[x.strip()for x in v.split(',')]for k,v in r}
  need(set(names)==set(declarations)and len(names)==len(r),'missing axiom print '+entry)
  return dict(package=package,entry=entry,source=sha(base/(entry+'.lean')),object=sha(base/'.lake/build/lib/lean'/(entry+'.olean')),audit=sha(target),output=sha(output),roots=names)
 with concurrent.futures.ThreadPoolExecutor(max_workers=3)as pool:checks=list(pool.map(inspect,operations))
 extras={r['package']+'::'+k:sorted(set(xs)-{'propext','Quot.sound','Classical.choice'})for r in checks for k,xs in r['roots'].items()if set(xs)-{'propext','Quot.sound','Classical.choice'}}
 receipt=dict(checks=checks,build_log_sha256=sha(log),jobs=done,printed_in_original_log=len(printed),all_original_log_lines_standard=all(x=='[propext, Classical.choice, Quot.sound]'for x in printed),extra_dependencies=extras,source=sha(Path(__file__)),scope='All direct theorems in both Lcm Solution modules, PropagationSolution and Phase2Solution, both DudekPlattNumerics exports and all theorems in the four Table4Evolution kernel modules. Overlapping consumers counted per entry point.')
 (out/'receipt.partial').write_text(json.dumps(receipt,indent=2)+'\n');(out/'receipt.partial').replace(out/'receipt.json')
 print('Rebuilt entries',len(checks),'roots',sum(len(x['roots']) for x in checks),'extra axioms',len(extras))
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
