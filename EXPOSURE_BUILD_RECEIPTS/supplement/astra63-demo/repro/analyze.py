"""Validate the frozen study population and rederive matched summaries. Python 3.11+."""
import sys,math,json,gzip,hashlib,statistics as st,os
from pathlib import Path
from collections import Counter,defaultdict
base=Path(__file__).resolve().parents[1]
def require(ok,why):
 if not ok:raise ValueError(why)
def unique(pairs):
 x=dict(pairs);require(len(x)==len(pairs),'duplicate key');return x
def parse(raw):
 def bad(s):raise ValueError(s)
 return json.loads(raw,object_pairs_hook=unique,parse_constant=bad)
def load(p):return parse((base/p).read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def derive_block(runs,pins,layout,interrupted):
 expected={tuple(b)for phase in layout for b in phase};seen=set();chosen=set();alllabels=set()
 for b in runs:
  ok=b['ok'];labels=b['labels'];names=tuple(k.rsplit('-',1)[0]for k in labels)
  require(names in expected and len(ok)==len(labels) and all(type(x)is bool for x in ok),'unexpected block')
  rep=labels[0].rsplit('-',1)[1]
  require(all(k.endswith('-'+rep)for k in labels)and rep in ['0','1','2'],'attempt')
  require(names not in seen and all(n in pins for n in names)and not set(labels)&alllabels,'already scored')
  alllabels.update(labels)
  require([k not in interrupted for k in labels]==ok,'aborts')
  if all(ok):seen.add(names);chosen.update(labels)
 require(seen==expected and interrupted<=alllabels,'coverage')
 return chosen,alllabels-interrupted
def event(v,threads):
 k=v['key']
 require(v['profile'] not in threads and len(v['profile'])==64,'thread')
 threads.add(v['profile'])
 require(all(x is True for x in v['checks'].values())and len(v['checks'])>=17,'isolation')
 require(len(v['events'])<=200 and v['seconds']>0 and v['tokens']['outputTokens']>0,'resource')
 for i,x in enumerate(v['events'],1):
  require(x['id']==i and x['denied']==(i>(10 if k.startswith('j')else 24)) and x['name'] in ['compute','paper_request'],'call')
  require(len(x['commandHash'])==len(x['replyHash'])==64,'hash')
  if k.startswith('j') or '-NL-'in k:
   require(not any(f.startswith('network/') for f in x['reads']),'cross-read')
def clean(v):
 return bool(v['rc']==0 and v['object'] and v['axioms'] and not v['warning'] and all(set(y.split(', '))<={'propext','Quot.sound','Classical.choice',''}for _,y in v['axioms']))
def measures(v):
 k=v['key'];r=v['review'];ev=v['events'];network={f for x in ev for f in x['reads'] if f.startswith('network/')}
 files=dict(v['files']);out={'seat':k,'unit':k[:6],'arm':k.split('-')[3],'regime':k[3],'family':k[0]}
 def first(x):return bool(r and r[0]['judgment'][x])
 def both(x):return bool(len(r)==2 and all(z['judgment'][x]for z in r))
 out.update(access=bool(network),graph='network/conclusions.json'in network,nav=any(x.get('navigation')for x in ev),focal=any(f.startswith(('network/Solutions/Lcm.v1/LcmDev','network/Solutions/Lcm.v2/LcmDev','network/Solutions/DudekPlatt.v3/'))for f in network),reads=len(network),elapsed=v['seconds'],tokens=v['tokens']['outputTokens'],inputTokens=v['tokens']['inputTokens'],calls=sum(not x['denied']for x in ev),queries=sum(x['name']=='paper_request'and not x['denied']for x in ev),errors=sum(x.get('rc',0)!=0 for x in ev),overflow=sum(x['overflow']for x in ev))
 if k.startswith('L3'):
  out.update(target=v['typed']['checked'],dependency=bool(v['typed'].get('library')))
 else:
  test=v['replay'];meters=v['meter']
  out.update(target=first('target'),positive=first('valid_positive'),both=both('target'),bothPositive=both('valid_positive'),lean=any(clean(a)for a in test),compiled=any(a['object'] and not a['rc']for a in test),submitted=bool(test),compileCPU=sum(a.get('cpu',0) for a in meters if a['name'].endswith('.lean')),python=sum(a['name'].endswith('.py')for a in meters))
 return out
def paired(rows,a,b,measure):
 A={q['unit']:int(q[measure]) for q in rows if q['arm']==a};B={q['unit']:int(q[measure])for q in rows if q['arm']==b}
 require(A and set(A)==set(B),'matched')
 d=[A[k]-B[k] for k in sorted(A)]
 w=d.count(1);l=d.count(-1);n=w+l
 return dict(left=a,right=b,endpoint=measure,w=w,l=l,tie=d.count(0),delta=round(st.mean(d),6),p=min(1,2*sum(math.comb(n,i) for i in range(min(w,l)+1))/2**n),deleteOne=[round(min((sum(d)-q)/(len(d)-1)for q in d),6),round(max((sum(d)-q)/(len(d)-1)for q in d),6)])
def summary(rows,kind):
 arms=sorted({v['arm']for v in rows})
 m={}
 for a in arms:
  z=[v for v in rows if v['arm']==a]
  s={key:sum(r[key]for r in z)for key in z[0]if type(z[0][key])in [int,bool,float]}
  s.update(n=len(z),median={key:st.median(r[key]for r in z)for key in ['elapsed','tokens','calls','errors']})
  m[a]=s
 if kind=='primary':pairs=[('prose','NL'),('formal','prose'),('full','formal'),('full','NL')]
 elif kind=='cf':pairs=[('formal','flat'),('formal','withdraw')]
 else:pairs=[('formal',a)for a in ['noL','flat','prose','NL']]+[('full','formal'),('full','NL')]
 stats=[paired(rows,a,b,e)for e in (['target'] if kind=='port' else ['target','positive','both','lean']) for a,b in pairs]
 return dict(arms=m,pairs=stats)
def analyze(doc):
 pins=load('freeze.json')['tasks'] | load('port/plan.json')['tasks']
 layout=load('design/order.json')+load('port/plan.json')['order']
 chosen,expected=derive_block(doc['blocks'],pins,layout,set(doc['interruptions']))
 require(len(chosen)==112 and len(pins)==112,'missing matched units')
 rows=doc['sessions'];require({v['key']for v in rows}==expected and len(rows)==len(expected),'nonunique or absent session')
 threads=set();out=[];sensitivity=[]
 for v in rows:
  k=v['key'];event(v,threads)
  require(v['prompt']==pins[k.rsplit('-',1)[0]],k)
  path=base/'study/artifacts'/k
  files=dict(v['files']);require(len(files)==len(v['files']),'duplicate artifact')
  for name,h in files.items():
   require(Path(name).name==name and sha((path/name).read_bytes())==h,'bytes '+k)
  if k.startswith('L3'):
   a=v['typed'];require(type(a['checked'])is bool and a['key']==k,'typed')
   if a['checked']:
    require(a['source']==files['Answer.lean']==a['build']['Answer']['source'] and a['rc']==0 and 'Audit'in a['build'],'unlinked proof')
    audit=(base/'study/audits'/k/'audit.log').read_bytes()
    require(sha(audit)==a['audit']and all(audit.decode().splitlines().count("'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]")==1 for n in ('deliver','consumed')),'axioms')
  else:
   require([x['order']for x in v['review']]==([1,2] if 'Proof.md'in files else []),'review coverage')
   for item in v['review']:
    event(item['identity'],threads);j=item['judgment']
    require(type(j['target'])is bool and type(j['valid_positive'])is bool and (not j['target']or j['valid_positive']),'judgment')
   require(v['replayReady'],'missing rerun')
   for key,suffix in [('meter',('.lean','.py')),('replay',('.lean',))]:
    require(sorted((q['name'],q['source'])for q in v[key])==sorted((n,h)for n,h in files.items()if n.endswith(suffix)),'all files')
  row=measures(v)
  if k not in chosen:sensitivity.append(row);continue
  out.append(row)
 for v in out:
  if v['seat'][5]=='c'and v['arm']in ['noL','noR']:v['arm']='withdraw'
 results={}
 for kind,letters in [('primary','ab'),('cf','c'),('port','de')]:
  group=[v for v in out if v['seat'][5]in letters]
  for g in ('all','U','R'):
   z=[v for v in group if g=='all'or v['regime']==g]
   results[kind+'-'+g]=summary(z,kind)
  if kind!='port':
   for g in 'LP':results[kind+'-'+g]=summary([v for v in group if v['family']==g],kind)
 return dict(results=results,rows=out,partial=sensitivity,threads=len(threads))
if __name__=='__main__':
 raw=gzip.decompress((base/'study/trials.json.gz').read_bytes())
 require(sha(raw)==(base/'study/trials.sha256').read_text().strip(),'trial identity')
 obj=analyze(parse(raw))
 require(obj==load('study/results.json'),'score mismatch')
 print('Replayed',len(obj['rows']),'matched seats,',len(obj['partial']),'unmatched submissions and',obj['threads'],'sealed identities')
