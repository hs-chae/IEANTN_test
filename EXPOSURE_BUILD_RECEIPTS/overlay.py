"""Fresh isolated application-object roots for the recovered general mathematical source files."""
import sys,os,re,json,hashlib,subprocess as sp
from pathlib import Path
n,extra,env,out=map(lambda v:Path(v).resolve(),sys.argv[1:5]);route=sys.argv[5]
def need(ok,why):
 if not ok:raise ValueError(why)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
e=json.load(open(env));app=n/'Solutions';old=extra/'Solutions'
base='RHFrontier.v1/pv';gauss='RHOnePrimeEvolution.v1'
if route=='anchor':
 roots=[old/base/'lean',app/'RH080Study.v1/pv/lean',app/base/'lean']
 requested=['FapMomentWeightCancellation','FiniteAnchorSource','FiniteAnchorNumerics','FiniteAnchorBinding']
elif route=='gaussian':
 roots=[old/gauss/'gaussian_kernel/examples',old/gauss/'gaussian_kernel',old/gauss/'gaussian_fourier',app/gauss/'gaussian_kernel',app/gauss/'gaussian_fourier',app/gauss/'gaussian_gap',app/'CH2.v6',n]
 requested=['GaussianMutationChecks','GaussianFirstCell','GaussianSampleCells','GaussianFourierAudit']
else:raise ValueError(route)
need(not out.exists() and sha(Path(e['compiler']))==e['compiler_sha256'],'fresh compiler')
out.mkdir();obj=out/'objects';obj.mkdir();audit={};records=[];plan={}
def walk(key):
 if key in plan or key.split('.')[0]in ('Mathlib','Init','Lean','Std','Lake','Batteries','Qq','Aesop'):return
 rel=Path(*key.split('.')).with_suffix('.lean');choices=[r for r in roots if (r/rel).is_file()]
 need(choices and len({sha(r/rel) for r in choices})==1,(key,choices))
 r=choices[0];p=r/rel;src=p.read_text()
 for sub in re.findall(r'(?m)^(?:public )?import +([A-Za-z0-9_.]+)',src):walk(sub)
 plan[key]=(r,p)
for k in requested:walk(k)
print(len(plan),list(plan),flush=True)
if route=='anchor':
 c=app/base/'finite_anchor.c';text=(old/base/'lean/FiniteAnchorSource.lean').read_text()
 need(bytes(map(int,re.findall(r'Char.ofNat (\d+)',text.split('def sourceChars')[1].split(']')[0])))==c.read_bytes(),'embedded source')
 need(sha(c)==sha(old/base/'finite_anchor.c'),'include_str C source');exe=out/'anchor';sp.run(['gcc','-std=c11','-O2','-Wall','-Wextra','-Werror',c,'-o',exe],check=True)
 values=sp.check_output([exe]);need(values.splitlines()[0]==b'384' and len(values.splitlines())==5,'anchor output')
 audit=dict(c_sha256=sha(c),binary=sha(exe),output=values.decode(),output_sha256=hashlib.sha256(values).hexdigest(),bytes_equal=True,coverage='Only count word targeted. Syntax and model execution are distinct from complete source-first PV.')
envp={'PATH':'/usr/bin:/bin','LEAN_PATH':':'.join([str(obj)]+[i['library'] for i in e['generic_dependencies']])}
for k,(r,p) in plan.items():
 t=obj/Path(*k.split('.')).with_suffix('.olean');t.parent.mkdir(exist_ok=True,parents=True)
 log=out/(k+'.log')
 with log.open('wb')as f:a=sp.run([e['compiler'],'-j1','-DmaxRecDepth=4096','-R',r,p,'-o',t],cwd=r,env=envp,stdout=f,stderr=sp.STDOUT)
 need(not a.returncode and t.is_file(),k)
 need('declaration uses \u0060sorry\u0060' not in log.read_text(),k)
 if k=='FiniteAnchorBinding':
  need("source_file_identity' does not depend on any axioms" in log.read_text() and "translation_unit_count' depends on axioms: [propext, Classical.choice, Quot.sound]" in log.read_text(),k)
  audit.update(kernel_log=log.read_text().strip())
 records.append(dict(module=k,source=sha(p),object=sha(t),log=sha(log)))
 print(k,flush=True)
(out/'RECEIPT.json').write_text(json.dumps(dict(route=route,bindings=audit,compiled=records,claim='module compilation only'),indent=2)+'\n')
