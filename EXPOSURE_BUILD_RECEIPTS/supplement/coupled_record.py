"""Independently confirm every selected analytic replay file and produce a path-free projection."""
from pathlib import Path
import sys,hashlib,json,gzip
def need(v,msg):
 if not v:raise ValueError(msg)
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def run(base,dest):
 raw=base/'RESULT.json';obj=json.loads(raw.read_bytes())
 need(sha(base/'PLAN.json')==obj['plan_sha256']and obj['status']=='FRESH_SELECTED_SOURCE_CLOSURE_PASS','result')
 need(obj['old_application_objects_used']is False and obj['physical_native_association_claimed']is False and obj['all_started_workers_drained']is True and obj['oom_events']==0,'scope')
 need(len(obj['records'])==len({k['module']for k in obj['records']})==674,'modules')
 need(len(obj['axioms'])==4 and all(set(x)=={'propext','Classical.choice','Quot.sound'}for x in obj['axioms'].values()),'audit axioms')
 need('RamanujanPV.CoupledLargeMargin.analytic_ray_gap_six_trillion'in obj['axioms'],'analytic ray')
 need(sha(base/'RESOURCE_OBSERVATIONS.jsonl')==obj['resource_observations_sha256'],'resource log')
 out={k:v for k,v in obj.items()if k not in ('records','final_disk')}
 out['audit_input_sha256']=sha(raw);out['records']=[]
 for row in sorted(obj['records'],key=lambda x:x['module']):
  need(row['source_unchanged_during_compile']is True and type(row['exit_code'])is int and row['exit_code']==0 and row['oom_or_sigkill_event']is False,row['module'])
  for key in ['source','object','stdout','stderr','rusage']:
   need(sha(Path(row[key]))==row[key+'_sha256'],(row['module'],key))
  out['records'].append({k:v for k,v in row.items() if k.endswith('_sha256')or k in ('module','seconds','peak_rss_bytes','memory_limit_bytes','exit_code')})
 payload=(json.dumps(out,sort_keys=True,indent=1)+'\n').encode()
 need(not any(s in payload for s in (b'/data/',b'/ryu/',b'/home/')),'absolute path')
 with gzip.GzipFile(str(dest),'xb',mtime=0)as f:f.write(payload)
 print(out['status'],len(out['records']),len(out['axioms']),sha(dest))
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
