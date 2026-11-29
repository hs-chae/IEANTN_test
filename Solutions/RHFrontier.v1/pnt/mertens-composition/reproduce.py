#!/usr/bin/env python3
"""Compile the two optional consumers after a completed exact2443 source replay."""
from pathlib import Path
import argparse,hashlib,importlib.util,json,os,re,subprocess,time
HERE=Path(__file__).resolve().parent

def need(v,m):
 if not v:raise ValueError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):
 def pairs(xs):
  d={}
  for k,v in xs:need(k not in d,'DuplicateJSONkey:'+k);d[k]=v
  return d
 return json.loads(p.read_text(),object_pairs_hook=pairs)
def publish(p,x):
 need(not p.exists(),'Receipt overwrite refused');t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(x,indent=2)+'\n');os.link(t,p);t.unlink()

def public_provider_associations(full,result,lock,ctx,expected):
 """Validate fresh producers and exact saved checkpoint producer receipts."""
 manifest=load(full/'SOURCES.json');rows={r['module']:r for r in manifest['modules']}
 need(len(rows)==len(manifest['modules'])==2443,'Duplicate/incomplete source graph')
 oldctx=load(full/'validated-context.json')
 for key in ['compiler_sha256','generic_dependencies','generic_lean_path']:
  need(oldctx[key]==ctx[key],'Actual full-replay generic context differs '+key)
 prefix_path=full/'PREFIX_ACCEPTANCE.json';prefix=load(prefix_path)
 need(prefix['source_manifest_sha256']==lock['public2443_manifest_sha256'],
      'Checkpoint source graph differs')
 need(result['prefix_acceptance_sha256']==sha(prefix_path),
      'Completed checkpoint acceptance receipt differs')
 saved=prefix['modules'];fresh={}
 for r in result['rows']:
  n=r['module'];need(n not in fresh,'Duplicate fresh producer '+n);fresh[n]=r
 need(not(set(saved)&set(fresh))and set(saved)|set(fresh)==set(rows),
      'Fresh/checkpoint producer partition differs from complete graph')
 if result['status']=='PASS_ALL_FROZEN_REGISTERED_CURRENT_MATH_SOURCE_REPLAY':
  need(not saved,'Fresh completion unexpectedly contains a checkpoint prefix')
 associations={}
 for n,h in expected.items():
  need(n in rows and rows[n]['source_sha256']==h,'Provider source graph differs '+n)
  if n in saved:
   entry=saved[n];receipt=Path(entry['receipt'])
   need(sha(receipt)==entry['receipt_sha256'],'Saved original receipt hash differs '+n)
   r=load(receipt);need(r==entry['compiled'],'Saved original compiler row differs '+n)
   need(sha(Path(entry['object']))==r['object_sha256'],
        'Original checkpoint object differs '+n)
  else:
   receipt=full/'logs'/(n.replace('.','_')+'.receipt.json');r=load(receipt)
   need(r==fresh[n],'Fresh completion/compiler receipt differs '+n)
  need(r['module']==n and r['returncode']==0 and r['source_sha256']==h,
       'Failed/mismatched full replay producer '+n)
  source=full/'sources'/rows[n]['group']/Path(*n.split('.')).with_suffix('.lean')
  need(sha(source)==h,'Full replay source snapshot differs '+n)
  imports=[]
  for line in source.read_text().splitlines():
   match=re.match(r'^import\s+(.+)',line)
   if match:imports+=match[1].split('--',1)[0].split()
  need(imports==rows[n]['imports'],'Provider recursive source imports differ '+n)
  for dep in imports:
   need(dep not in rows or dep in expected,'Provider source closure incomplete '+dep)
  for ext in ['stdout','stderr','time']:
   need(sha(receipt.parent/(n.replace('.','_')+'.'+ext))==r[ext+'_sha256'],
        'Actual original compiler log differs '+n+'/'+ext)
  diagnostics=(receipt.parent/(n.replace('.','_')+'.stdout')).read_text()+'\n'+(receipt.parent/(n.replace('.','_')+'.stderr')).read_text()
  need(re.search(r'(?m)(?:^|:\d+:\d+: )error:|PANIC|sorryAx',diagnostics)is None,
       'Original compiler diagnostic '+n)
  associations[n]=r
 return associations

def main():
 ap=argparse.ArgumentParser(allow_abbrev=False);ap.add_argument('--context',type=Path,required=True);ap.add_argument('--full-run',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--preflight-only',action='store_true');a=ap.parse_args()
 need(not os.path.lexists(a.out),'Fresh output required');lock=load(HERE/'SOURCE_LOCK.json');need(sha(HERE/'bootstrap_context.py')==lock['bootstrap_sha256'],'Generic checker source changed')
 spec=importlib.util.spec_from_file_location('locked_generic_check',HERE/'bootstrap_context.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);ctx,_=mod.validate_context(load(a.context));need(ctx['compiler_sha256']==lock['compiler_sha256'],'Compiler differs')
 full=a.full_run.resolve(strict=True);result=load(full/'RESULT.json');bank=full/'objects';need(bank.is_dir(),'Full2443 object bank absent');current=sha(full/'RESULT.json')==lock['original_current_full_result_sha256'];expected={r['module']:r['source_sha256']for r in lock['provider_import_closure']};associations={}
 need(len(expected)==len(lock['provider_import_closure'])==356,'Exact356 distinct provider modules required')
 if current:
  need(result['status']=='PASS_COMBINED_CURRENT_STUDY_SOURCE_CLOSURE_ALL_REGISTERED_MODULES'and result['source_modules']==2443,'Incomplete current-study provider');need(result['old_predecessor_application_cache_used']is False and result['frozenDsupport_used']is False,'Predecessor/DEV context forbidden');p=HERE/'CURRENT_STUDY_PROVIDER_ASSOCIATION.json';need(sha(p)==lock['current_association_sha256'],'Original provider associations changed');records=load(p)['modules'];associations={r['module']:r for r in records}
 else:
  need(result['status']in ['PASS_ALL_FROZEN_REGISTERED_CURRENT_MATH_SOURCE_REPLAY','PASS_ALL_REGISTERED_MODULAR_SAME_GRAPH_SOURCE_REPLAY']and result['modules']==2443 and result['full_scope']is True,'Complete2443 public replay required,not scoped/preflight');need(result['manifest_sha256']==lock['public2443_manifest_sha256']and sha(full/'SOURCES.json')==lock['public2443_manifest_sha256'],'Exact2443 source graph differs');need(result['application_objects_from_exact_current_replay_graph_only']is True,'Only exact current-study graph permitted')
  associations=public_provider_associations(full,result,lock,ctx,expected)
 need(result['compiler_sha256']==lock['compiler_sha256'],'Provider compiler differs')
 for n,h in expected.items():
  r=associations[n];p=bank/Path(*n.split('.')).with_suffix('.olean');need(r['source_sha256']==h,'Provider source identity differs '+n);need(p.is_file()and sha(p)==r['object_sha256'],'Provider object bytes differ '+n)
 for r in lock['source_modules']:need(sha(HERE/r['source'])==r['sha256'],'Addendum source changed '+r['module'])
 a.out.mkdir(parents=True)
 if a.preflight_only:
  publish(a.out/'RESULT.json',{'status':'PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE','provider_closure_modules':len(expected),'full_result_sha256':sha(full/'RESULT.json')});return
 objects=a.out/'objects';objects.mkdir();source=a.out/'source';source.mkdir();logs=a.out/'logs';logs.mkdir();env=dict(os.environ,LEAN_PATH=':'.join([str(objects.resolve()),str(bank),ctx['generic_lean_path']]));started=time.monotonic();compiled=[]
 try:
  for r in lock['source_modules']:
   n=r['module'];s=source/(n+'.lean');s.write_bytes((HERE/r['source']).read_bytes());obj=objects/(n+'.olean');out=logs/(n+'.stdout');err=logs/(n+'.stderr');tm=logs/(n+'.time');cmd=['/usr/bin/time','-v','-o',str(tm.resolve()),ctx['compiler'],'-j1','-DElab.async=false','--root='+str(source.resolve()),'-o',str(obj.resolve()),str(s.resolve())];stamp=time.monotonic()
   with out.open('w')as o,err.open('w')as e:p=subprocess.run(cmd,cwd=source,env=env,stdout=o,stderr=e)
   text=out.read_text()+err.read_text();need(p.returncode==0,'Compiler failed '+n+':'+text[-2500:]);need(sha(s)==r['sha256'],'Source changed during compilation');roots={name:sorted(v.strip()for v in values.split(',')if v.strip())for name,values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",text)}
   for name in lock['roots']:need(name in roots and set(roots[name])<={'propext','Classical.choice','Quot.sound'},'Missing/nonstandard root '+name)
   if n.endswith('Audit'):need('FINITE_MERTENS_ACTUAL_AUDIT_PASS roots2 directcanonical2 closure10 sourceargs10 forbidden18'in text,'Actual provider/value audit incomplete')
   receipt={'module':n,'source_sha256':sha(s),'object_sha256':sha(obj),'returncode':p.returncode,'seconds':time.monotonic()-stamp,'command':cmd,'roots':roots,'stdout_sha256':sha(out),'stderr_sha256':sha(err),'time_sha256':sha(tm)};publish(logs/(n+'.receipt.json'),receipt);compiled.append(receipt)
  for n,h in expected.items():need(sha(bank/Path(*n.split('.')).with_suffix('.olean'))==associations[n]['object_sha256'],'Provider changed during replay')
  publish(a.out/'RESULT.json',{'status':'PASS_TWO_SOURCE_ACTUAL_SAFE_THETA_TO_FINITE_MERTENS_COMPOSITION','seconds':time.monotonic()-started,'rows':compiled,'provider_full_run_result_sha256':sha(full/'RESULT.json'),'provider_source_closure_modules':len(expected),'provider_is_completed2443_current_graph':True,'extra_application_banks_used':False,'old_predecessor_banks_used':False,'new_source_modules':2,'exact_std3_roots':lock['roots'],'direct_canonical_value_edges':2,'closure_edges':10,'five_source_arguments_used_each':True,'false_theta_integer_LN_native_paths_excluded':True,'core_registry_Lake_or2443_graph_modified':False,'numerical_or_literature_hypotheses_discharged':False,'compiler_sha256':ctx['compiler_sha256'],'source_lock_sha256':sha(HERE/'SOURCE_LOCK.json')})
 except BaseException as e:
  publish(a.out/'FAILURE.json',{'status':'NO_ADDENDUM_ACCEPTANCE','error':str(e),'completed':len(compiled)});raise
 print('PASS_TWO_SOURCE_ACTUAL_SAFE_THETA_TO_FINITE_MERTENS_COMPOSITION')
if __name__=='__main__':main()
