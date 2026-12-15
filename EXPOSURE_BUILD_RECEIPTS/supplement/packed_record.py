"""Independently confirm every selected packed replay file and produce a path-free projection."""
from pathlib import Path
import sys,hashlib,json,gzip
def need(v,msg):
 if not v:raise ValueError(msg)
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def run(root,dest):
 base=root/'build';front=json.loads((root/'RESULT.json').read_bytes())
 cmds=front['commands']
 need(front['status']=='COMPLETE_CLEAN_PACKED_MILLION_SOURCE_REPLAY' and front['modules']==549 and front['prepared_source_reused'] is False and front['old_application_objects_used'] is False and len(cmds)==4,'frontend')
 need(sha(base/'RESULT.json')==front['build_result_sha256'] and sha(root/'frontend.py')==front['script_sha256'],'front source')
 directory=Path(cmds[0]['command'][1]).parent
 lock=directory.parent/'evidence/packed-numerical-source-v1/BOUND_SOURCE_LOCK.json'
 need(sha(lock)==front['source_lock_sha256']=='998aedbfe05a86818e6548e57c03925d55bd8f58afe0cb83d2bd53673427abba','lock')
 entries=json.loads(lock.read_bytes()); expected={k['module']:k['source_sha256'] for k in entries['modules']}
 need(len(expected)==len(entries['modules'])==549,'source census')
 need(sha(directory/'reproduce_guarded_coupled_closure.py')==front['helper_sha256'],'helper')
 for i,cmd in enumerate(cmds):
  need(type(cmd['exit_code'])is int and cmd['exit_code']==0 and sha(Path(cmd['command'][1]))==cmd['script_sha256'],'inputs')
  for k in ['stdout','stderr']:need(sha(root/f'command-{i:02d}.{k}')==cmd[k+'_sha256'],'generator')

 raw=base/'RESULT.json';obj=json.loads(raw.read_bytes())
 need(sha(base/'PLAN.json')==obj['plan_sha256']and obj['status']=='FRESH_SELECTED_SOURCE_CLOSURE_PASS','result')
 need(obj['old_application_objects_used']is False and obj['physical_native_association_claimed']is False and obj['all_started_workers_drained']is True and obj['oom_events']==0,'scope')
 need(len(obj['records'])==len({k['module']for k in obj['records']})==550,'modules')
 need(set(obj['axioms'])==set(entries['theorems'])and len(obj['axioms'])==3 and all(set(x)=={'propext','Classical.choice','Quot.sound'}for x in obj['axioms'].values()),'audit axioms')
 need('RamanujanPV.PackedSieveResult.source_linked_real_interval'in obj['axioms'],'analytic ray')
 need(sha(base/'RESOURCE_OBSERVATIONS.jsonl')==obj['resource_observations_sha256'],'resource log')
 out={k:v for k,v in obj.items()if k not in ('records','final_disk')}
 out['audit_input_sha256']=sha(raw);out['records']=[]
 for row in sorted(obj['records'],key=lambda x:x['module']):
  need(row['source_unchanged_during_compile']is True and type(row['exit_code'])is int and row['exit_code']==0 and row['oom_or_sigkill_event']is False,row['module'])
  for key in ['source','object','stdout','stderr','rusage']:
   need(sha(Path(row[key]))==row[key+'_sha256'],(row['module'],key))
  out['records'].append({k:v for k,v in row.items() if k.endswith('_sha256')or k in ('module','seconds','peak_rss_bytes','memory_limit_bytes','exit_code')})
 found={k['module']:k['source_sha256']for k in out['records']}
 need(all(found.get(k)==h for k,h in expected.items()),'all actual locked sources')
 out['frontend']={k:v for k,v in front.items()if k!='commands'}
 out['frontend']['commands']=[{k:v for k,v in r.items()if k!='command'}for r in cmds]
 payload=(json.dumps(out,sort_keys=True,indent=1)+'\n').encode()
 need(not any(s in payload for s in (b'/data/',b'/ryu/',b'/home/')),'absolute path')
 with gzip.GzipFile(str(dest),'xb',mtime=0)as f:f.write(payload)
 print(out['status'],len(out['records']),len(out['axioms']),sha(dest))
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
