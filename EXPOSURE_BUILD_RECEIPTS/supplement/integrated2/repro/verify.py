"""Offline verification of sealed assignments, decision links, sources and delivered-output ledger."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from collections import Counter
import statistics as st,datetime
def check():
 cfg=load(base/'freeze.json')
 for rel,h in cfg['files'].items():
  if rel in ('tools/bwrap','tools/rg') or rel.startswith('control/model/'):continue
  need(digest((base/rel).read_bytes())==h,'frozen '+rel)
 from importlib.util import spec_from_file_location,module_from_spec
 sys.path.insert(0,str(base/'tools'))
 from freeze import schedule,task
 need(cfg['order']==schedule()and len(cfg['tasks'])==36,'frozen allocation')
 for k,v in cfg['tasks'].items():need([digest(task(k,j).encode()) for j in range(1,9)]==v,'prompts')
 runs=load(study/'runs.json.gz');judges=runs['judges'];trials=runs['trials']
 all_keys=sorted(trials)
 need(len(trials)==36 and sorted(k.rsplit('-',1)[0]for k in trials)==sorted(cfg['tasks']),'paired population')
 need(len(judges)==len(runs['links']),'assessments')
 selected=[k for b in runs['blocks'] if all(b['ok'])for k in b['labels']]
 need(sorted(selected)==all_keys and all(b['labels'][0][:2]==b['labels'][1][:2] for b in runs['blocks']),'selection')
 ids=set();reviews=load(study/'reviews.json.gz');source=load(study/'sources.json.gz')
 need(sorted(source['dirs'])==all_keys,'source coverage')
 for h,raw in source['objects'].items():need(digest(raw.encode())==h,'source bytes')
 mapping=load(study/'mapping.json')
 seen=set()
 sys.path.insert(0,str(base/'review'))
 from judge import key,prompt,folder,mask
 masked=load(study/'masked.json.gz')
 for a,x in runs['links'].items():
  k=x['key'];f=x['kind'];h=key(k)
  need(k in trials and a.startswith(folder(k,f)+'-')and judges[a]['turns'][0]['prompt']==digest(prompt(k,f).encode()),'reader')
  need((h,f)not in seen,'unique')
  seen.add((h,f))
  need({n:p for n,p in x['files'].items() if n.startswith('C')}=={f'C{i}/'+n:p for i,d in enumerate(masked['dirs'][h],1)for n,p in d.items()},'blind files')
  need({n for n in x['files'] if not n.startswith('C')}==({'Note.txt','A.json','N.json','D.json'} if f=='X'else {'Note.txt'}),'specialist input')
 need(seen=={(a,f)for a,q in reviews.items()for f in q},'opinions')
 for k,s in {**trials,**judges}.items():
  need(s['session'] not in ids and set(s['checks'])==set('memory_options_off web_disabled apps_disabled no_enabled_mcp_config fresh no_environments instructions_empty exact_model read_only_network_off features_locked gate_active mcp_empty model_in_catalog provider memory_fresh no_warnings completed'.split()) and all(x is True for x in s['checks'].values()),'session')
  ids.add(s['session'])
  mount=s['mount']
  need(mount['books']==cfg['papers'] and mount['library']==(cfg['full'] if s['arm']=='full'else None),'inputs match')
  need(mount['empty'] is True or k not in trials,'workspace')
  need(k in trials or s['arm']=='NL','review arm')
  cp=s['turns'];need(len(cp)==(8 if k in trials else 1),'wrong count')
  if k in trials:
   need(s['arm']==k.split('-')[1] and [t['prompt'] for t in cp]==cfg['tasks'][k.rsplit('-',1)[0]],'arm')
   need(mapping[k.rsplit('-',1)[0]]==key(k)and len(source['dirs'][k])==8,'identity')
   for i,z in enumerate(masked['dirs'][key(k)]):
    dirs=cp[2*i+1]['files']
    for name,h in z.items():
     if name=='message.txt'and 'Proof.md'not in dirs:continue
     need(h in [v for f,v in dirs.items() if mask(f)==name] or any(j==i+1 and n==name and b==h and a in dirs.values() for j,n,a,b in masked['edits'][key(k)]),'masked identity')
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
  need(all(n<=(8 if j<0 else 28 if k in trials else 32)for j,n in c.items()),'quota')
 need(len(ids)==len(trials)+len(judges),'unique sessions')
 return trials,reviews
if __name__=='__main__':print('verified',len(check()[0]),'trials')
