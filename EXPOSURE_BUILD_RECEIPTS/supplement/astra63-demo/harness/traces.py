"""Public evidence of observed displays, revisions and failed steps. No agent conversations."""
from collect import *
import difflib
def signal(arg,resp):
 markers=['navigate.py','conclusions.json','LcmDev.lean','GUIDE.md','Solution.lean','criterion','σnorm','primeCounting','DudekPlatt','Shifts.lean','Bounds.lean','/network/IEANTN','tools/prove.py','lean -','python3','gcc','g++','nvcc']
 return [m for m in markers if m in arg], [m for m in markers if m in resp]
def emit(rows):
 a={};b={};checked=0;dirs={}
 for v in rows:
  k=v['key'];r=ROOT/'private'/('ports' if k.startswith('L3')else 'runs')/k
  arm=k.split('-')[3];view=ROOT/'compute/network'/arm
  ee=read(r/'entry.json')
  ev=lines(r/'calls.jsonl');s=read(r/'seal.json')
  require(len(ev)==len(v['events']),'log count')
  phases=[];previous={}
  for x,z in zip(v['events'],ev):
   require(x['commandHash']==sha(z['argument'].encode())and x['replyHash']==sha(z['reply'].encode()),'proof record')
   if z.get('denied'):continue
   obj=json.loads(z['reply'])
   if z['name']=='paper_request':continue
   out=obj['stdout'];err=obj['stderr']
   item=dict(n=x['id'],time=z['at'],truncated=obj['truncated'],exit=obj['exit_code'])
   if 'edits'in x:
    item['updated']=[name for name,h in x['edits'].items()if previous.get(name)!=h]
    previous=x['edits']
   item['actions'],item['mentions']=signal(z['argument'].split('<<')[0],out)
   item['displays']={}
   strings=set(q.strip()for q in out.splitlines()if len(q.strip())>=24)
   for n in x['reads']:
    if not n.startswith('network/'):continue
    path=n.split('/',1)[1]
    if not (path=='GUIDE.md' or path.startswith(('Solutions/Lcm.v','Solutions/DudekPlatt.v','IEANTN/Nodes/DudekPlatt/','IEANTN/Nodes/Lcm/'))and path.endswith('.lean')):continue
    f=view/path
    require(f.is_file(),'view source')
    if f not in dirs:dirs[f]=(f.read_text().splitlines(),hashfile(f))
    lines0,h=dirs[f]
    match=[i for i,l in enumerate(lines0,1)if l.strip()in strings]
    if match:item['displays'][path]=dict(source=h,lines=match)
   item['notice']=[word for word in ('error:','Traceback','No such file','timed out','AssertionError','unsolved goals','depends on axioms','unknown identifier','type mismatch')if word.lower()in (err+out).lower()]
   phases.append(item)
  a[k]=phases
  for participant,folder in [(v,r)]+[(rev['identity'],R/rev['identity']['key'])for rev in v['review']]:
   events=lines(folder/'broker/events.jsonl')
   calls=[c for c in participant['events']if c['name']=='paper_request'and not c['denied']]
   replies=[t for t in events if 'verified_reply_sha256'in t]
   require(len(calls)==len(replies),'broker count '+k)
   for c,t in zip(calls,replies):
    require(t['verified_reply_sha256']==c['replyHash'],'paper reply')
    val=t['result'];rec={'number':c['id'],'response':c['replyHash'],'status':val['status'],'end':t['completed'],'apiEvents':len(t['accounts'])}
    if val['status']=='delivered':
     rec.update(pdf=val['paper']['sha256'],text=val['paper']['text_sha256'],url=val['paper']['url'],pages=val['paper'].get('pages'))
     checked+=1
    if 'entries'in val:rec['matches']=[{k:row[k]for k in ['title','year','doi','source']if k in row}for row in val['entries']]
    b.setdefault(participant['key'],[]).append(rec)
 print(len(a),'timelines',sum(map(len,b.values())),'paper requests',checked,'delivered')
 save(data/'timeline.json',a);save(data/'paper-log.json',b)
if __name__=='__main__':emit(read(ROOT/'records/snapshot.json'))
