"""Offline integrity and score replay. No model, Lean installation or network needed."""
import sys,os,gzip,re,json,hashlib,subprocess as sp
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import base,sha,parse,require,load,analyze
def verify_chain(allrows):
 timeline=load('study/timeline.json');brokers=load('study/paper-log.json')
 second=load('study/second.json');source=load('study/source.json');trials=source['trials']
 require(set(allrows)==set(timeline)==set(second),'replication scope')
 require(set(trials)=={k for k,v in allrows.items()if 'typed'in v},'source scope')
 paper=set()
 for k,v in allrows.items():
  files=dict(v['files']);m=second[k]
  require(m['key']==k and m['source']==files,'second replay')
  if 'typed' in v:
   t=v['typed'];a=trials[k];mt=m['metrics']
   require(t['checked'] is a['checked'],'source validity')
   require(a['reads']==[x['id'] for x in v['events'] if any(n.startswith('network/Solutions/Lcm.') and n.endswith('/LcmDev.lean') for n in x['reads'])],'solution reads')
   if 'Answer.lean'in files:
    require(mt['rc']==t['rc'] and mt['rssKiB']>0 and mt['cpu']>0,'typed timing')
   if t['checked']:
    audit=(base/'study/audits'/k/'audit.log').read_text()
    refs=sorted(set(re.findall(r'^LIBRARY (\S+)',audit,re.M)))
    require(t['library']==refs and a['gainInClosure']==('LcmDev.Criterion.'+source['member'] in refs),'gain ancestry')
    for n,i in a['extractions']:
     require(n in files and 'theorem Criterion.'+source['member'] in (base/'study/artifacts'/k/n).read_text().splitlines()[i-1],'extraction')
  else:require(m['metrics'] is None,'unexpected meter')
  log=[(x['id'],x['rc'])for x in v['events'] if x['name']=='compute' and not x['denied']]
  require(log==[(w['n'],w['exit'])for w in timeline[k]],'timeline')
  for q in [v]+[r['identity']for r in v['review']]:
   z=[(x['id'],x['replyHash'],x['status'],x.get('paper'))for x in q['events'] if x['name']=='paper_request'and not x['denied']]
   if z:paper.add(q['key'])
   require(z==[(x['number'],x['response'],x['status'],x.get('pdf'))for x in brokers.get(q['key'],[])],'paper delivery')
 require(paper==set(brokers),'broker scope')
 it=load('study/intervention.json');key=it['key'];f=dict(allrows[key]['files'])
 require(it['lemma']==source['sha256']and it['bytes']==source['length']==7467 and it['member']==source['member'],'deleted lemma')
 require(trials[key]['gainInClosure'] and f['Answer.lean']==it['answer'],'dependent consumer')
 tests=it['results']
 require([t['condition']for t in tests]==['baseline','placebo','withdraw','restore'],'experiment arms')
 for i,t in enumerate(tests):
  require(t['ok'] is (i!=2) and t['rc']==int(i==2),'intervention verdict')
  require(t['modules']['CoreLcm']['source']==t['source']and (t['source']==f['CoreLcm.lean'])==(i in (0,3)),'input change')
  if i==2:require('Answer.lean:53:'in t['diagnostic']and it['member']in t['diagnostic']and 'Answer'not in t['modules'],'failure cause')
  else:require(t['modules']['Answer']['source']==it['answer']and t['audit']==t['modules']['Audit']['log'],'fixed consumer')

def verify():
 pins=load('freeze.json');port=load('port/plan.json')
 for k,v in pins['frozen_files'].items():
  if k.startswith('control/model/')or k in ['tools/freeze.py','tools/bwrap']:continue
  src=base/k if k.startswith('design/')else base/'harness'/k
  require(sha(src.read_bytes())==v,k)
 def run(name):return sp.check_output([sys.executable,'-IB','-OO',base/name])
 require(parse(run('design/schedule.py'))==load('design/order.json'),'task order')
 sys.path.insert(0,str(base/'design'))
 from schedule import task
 require(all(sha(task(k).encode())==h for k,h in pins['tasks'].items()),'task digest')
 require(parse(run('port/order.py'))==port,'typed prompts')
 for name in ['triples','cases','endpoint']:
  require(parse(run('repro/'+name+'.py'))==load('repro/'+name+'.json'),name)
 expect=['L 7 9967 10067 9968','L 9 11551 11677 11562','R 3400 -166 406 285230179','R 4096 112 129 7695029']
 require(run('design/derive.py').decode().splitlines()==expect,'new inputs')
 raw=gzip.decompress((base/'study/trials.json.gz').read_bytes())
 require(sha(raw)==(base/'study/trials.sha256').read_text().strip(),'snapshot')
 doc=parse(raw);out=analyze(doc)
 require(out==load('study/results.json'),'results')
 checks=load('study/controls.json');x=checks['local']
 require(x['passed']is True and len(x['checks'])==41 and all(z is True for z in x['checks'].values()),'control failure')
 for a in ['NL','formal','full','prose']:
  q=checks['agentProbes']['check'+a]
  require(len(q['checks'])==21 and all(z is True for z in q['checks'].values())and q['arm']==a and q['export']==pins['inputs']['full' if a=='NL'else a]and q['papers']==pins['papers'],'control')
 valid={v['seat']:v for v in out['rows']};allrows={v['key']:v for v in doc['sessions']}
 for k,r in allrows.items():
  for seat in [r]+[a['identity']for a in r['review']]:
   require(set(seat['checks'])==set(checks['agentProbes']['checkfull']['checks'])-{'toolset_match','positive_and_negative_controls','actual_callbacks','sealed_identical'},'controls')
   for f in ['profile','receipt','seal','prompt']:
    require(re.fullmatch('[a-f0-9]{64}',seat[f]),f)
   for z in seat['events']:
    require(type(z['denied'])is bool and type(z['overflow'])is bool,'status')
    if z.get('denied'):continue
    if z['name']=='paper_request':
     require(('paper'in z)==(z['status']=='delivered'),'delivery')
    else:require(type(z['rc'])is int,'compute')
  if k.startswith('L3'):
   typed=r['typed']
   if 'Answer.lean' in dict(r['files']):
    for log,field in [('compile','log'),('audit','audit')]:
     require(sha((base/'study/audits'/k/(log+'.log')).read_bytes())==typed[field],'log')
    if typed['checked']:
     b=typed['build']
     require(all(v['admit_warning']is False for v in b.values()),'admit')
     require(b['Audit']['log']==typed['audit'] and b['Answer']['source']==typed['source'],'linkage')
   else:require(typed['checked']is False,'missing answer')
  else:
   require(sorted((q['name'],q['source'])for q in r['python'])==sorted((n,h)for n,h in r['files']if n.endswith('.py')),'python')
   for review in r['review']:
    j=review['judgment']
    require(j['extra'] in ['supported','none','partial','invalid'] and all(type(j[x])is str and bool(j[x].strip()) for x in ['bound','issues','check','assumptions']),'referee')
 limit=load('study/limit.json');v=allrows[limit['seat']]
 e=v['events'][limit['call']-1]
 require(e['commandHash']==sha(limit['command'].encode())==limit['commandHash'] and abs(e['s']-limit['seconds'])<0.01 and e['rc']==limit['exit']==143,'incident')
 require(v['events'][11]['rc']==0 and all(v['events'][11]['edits'][k]==dict(v['files'])[k] for k in ('Answer.lean','Criterion.lean')),'pre-intervention proof')
 verify_chain(allrows)
 import checks as study_checks
 require(study_checks.index()==load('study/index.json'),'evidence map')
 study_checks.comparisons()
 import kernel
 kernel.verify(doc,load('study/kernel.json'))
 sys.path.insert(0,str(base/'evolution'))
 import replay
 replay.verify(load('study/evolution.json'))
 receipts=load('study/consumer-builds.json')
 require(set(receipts)=={q.name for q in (base/'consumers').iterdir()},'coverage')
 for k,b in receipts.items():
  a=load('consumers/'+k+'/origin.json')
  require(k in valid and k[0]=='P' and a['sha256']==dict(allrows[k]['files'])[a['name']]==b['Participant']['source'],'participant')
  require(b['Consumer']['source']==sha((base/'consumers'/k/'Consumer.lean').read_bytes()) and all(v['admit_warning']is False for v in b.values()),'consumer')
 print('Replayed',len(valid),'matched seats,',len(out['partial']),'excluded submissions,',out['threads'],'identities and',len(receipts),'mapped Lean consumers.')
if __name__=='__main__':verify()
