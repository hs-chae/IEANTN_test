"""Offline verification of sealed assignments, decision links, sources and delivered-output ledger."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
def check():
 cfg=load(base/'freeze.json')
 for rel,h in cfg['files'].items():
  if rel in ('tools/bwrap','tools/rg') or rel.startswith('control/model/'):continue
  need(digest((base/rel).read_bytes())==h,'frozen '+rel)
 from importlib.util import spec_from_file_location,module_from_spec
 sys.path.insert(0,str(base/'tools'))
 from freeze import schedule,task
 need(cfg['order']==schedule()and len(cfg['tasks'])==36,'frozen allocation')
 for k,v in cfg['tasks'].items():need([digest(task(k,j).encode()) for j in range(1,5)]==v,'prompts')
 runs=load(study/'runs.json.gz');judges=runs['judges'];trials=runs['trials']
 all_keys=sorted(trials)
 need(len(trials)==36 and sorted(k.rsplit('-',1)[0]for k in trials)==sorted(cfg['tasks']),'paired population')
 need(len(judges)==108,'assessments')
 selected=[k for b in runs['blocks'] if all(b['ok'])for k in b['labels']]
 need(sorted(selected)==all_keys and all(b['labels'][0][:2]==b['labels'][1][:2] for b in runs['blocks']),'selection')
 ids=set();reviews=load(study/'reviews.json.gz');source=load(study/'sources.json.gz')
 need(sorted(source['dirs'])==all_keys==sorted(reviews),'source coverage')
 for h,raw in source['objects'].items():need(digest(raw.encode())==h,'source bytes')
 second=load(study/'second.json.gz');q=second['reports'];extra=second['challenges']
 need(len(extra)==36 and sorted(q)==all_keys and {e['code']for e in q.values()}==set(extra),'review coverage')
 for k,report in q.items():
  need(report['k']==k and set(report['files'])==set(reviews[k]['L']['files'])|{'L.json','R.json','A.json'},'review files')
  for a in 'LRA':
   review=reviews[k][a]
   need(all(report['files'][p]==h for p,h in review['files'].items()),'manuscripts')
  need([z['j']for z in report['result']['check']]==[1,2,3,4],'review progress')
 for k,s in {**trials,**judges,**extra}.items():
  need(s['session'] not in ids and set(s['checks'])==set('memory_options_off web_disabled apps_disabled no_enabled_mcp_config fresh no_environments instructions_empty exact_model read_only_network_off features_locked gate_active mcp_empty model_in_catalog provider memory_fresh no_warnings completed'.split()) and all(x is True for x in s['checks'].values()),'session')
  ids.add(s['session'])
  mount=s['mount']
  need(mount['books']==cfg['papers'] and mount['library']==(cfg['full'] if s['arm']=='full'else None),'inputs match')
  need(mount['empty'] is True or k not in trials,'workspace')
  need(k in trials or s['arm']=='NL','review arm')
  cp=s['turns'];need(len(cp)==(4 if k in trials else 1),'wrong count')
  if k in trials:
   need(s['arm']==k.split('-')[1] and [t['prompt'] for t in cp]==cfg['tasks'][k.rsplit('-',1)[0]],'arm')
   links=reviews[k]
   need(set(links)==set('LRA'),'review tasks')
   for a,v in links.items():need(v['k']==k and v['kind']==a and v['code']in judges and judges[v['code']]['arm']=='NL','blind assignment')
   need(len(source['dirs'][k])==4,'source checkpoints')
   for i,v in enumerate(source['dirs'][k]):
    for f,h in v.items():need(cp[i]['files'][f]==h and h in source['objects'],'seal')
  c=Counter()
  for n,v in enumerate(s['calls'],1):
   need(v['n']==n and v['name']in ['compute','paper_request'] and 1<=v['turn']<=len(cp),'actions')
   for field in ('sha256','query_hash','access_hash'):need(re.fullmatch('[a-f0-9]{64}',v[field]),'digest')
   need(type(v['denied'])is bool,'denial')
   if v['denied']:continue
   c[v['turn']]+=1
   if v['name']=='paper_request':
    c[-v['turn']]+=1
    if v['status']=='delivered':
     for field in ('sha256','text_sha256'):need(re.fullmatch('[a-f0-9]{64}',v['document'][field]),'document')
  need(all(n<=(8 if j<0 else 20 if k in trials else 24)for j,n in c.items()),'quota')
 need(len(ids)==180 and {v['code']for r in reviews.values()for v in r.values()}==set(judges),'identity')
 expected=set()
 for k in trials:
  seen=set()
  for t in reversed(trials[k]['turns']):
   for f,h in t['files'].items():
    if f.endswith(('.py','.cpp','.c','.cc')) and (f,h)not in seen and re.fullmatch('[A-Za-z_0-9][A-Za-z_0-9./+-]*',f):
     expected.add((k,t['j'],f,h));seen.add((f,h))
 for v in load(study/'replays.json'):
  expected.remove(tuple(v[k]for k in ['k','j','f','h']))
  for a in ['stdout','stderr']:need(re.fullmatch('[0-9a-f]{64}',v[a]),'replay')
 need(not expected,'source replays missing')
 return trials,reviews
if __name__=='__main__':print('verified',len(check()[0]),'trials')
