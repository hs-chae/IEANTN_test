import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from collections import Counter
import statistics as st,datetime
def cost(t,units):
 cp=t['turns'];calls=t['calls']
 dt=lambda t:datetime.datetime.fromisoformat(t).timestamp()
 start=dt(cp[0]['begin']);end=dt(cp[-1]['at'])
 c=[v for v in calls if v['name']=='compute'and not v['denied']]
 p=[v for v in calls if v['name']=='paper_request'and not v['denied']]
 r=cp[-1]['tokens']
 return dict(generated=r['outputTokens'],input=r['inputTokens'],cached=r['cachedInputTokens'],uncached=r['inputTokens']-r['cachedInputTokens'],wall=round(end-start,3),compute=len(c),academic=len(p),paperSeconds=round(sum(v['seconds']for v in p),3),shellSeconds=round(sum(v['seconds']for v in c),3),wait420=sum(v['code']==124 and v['seconds']>=419 for v in c),queue=round(sum(v['queue'] or 0 for v in c),4),queueMissing=sum(v['gpu']and v['queue']is None for v in c),peakWork=max([v['usage']for v in calls]or[0]),timeUser=round(sum(float(v['resource'].split()[0])for v in c),3),timeSystem=round(sum(float(v['resource'].split()[1])for v in c),3),peakTimeRSS=max([int(v['resource'].split()[2])for v in c]or[0]),reasoning=r.get('reasoningOutputTokens',0),failed=sum(v['code']!=0 for v in c),gpu=sum(v['gpu']for v in c),denied=sum(v['denied']for v in calls),overflow=sum(v['overflow']for v in calls),cpuProxy=round(sum(v['meter'][0]for v in c if v['meter'])/units['ticks'],3),observed=sum(bool(v['meter'])for v in c),prior=sum(dt(v['at'])<units['start']for v in c),maxRSSProxy=round(max((v['meter'][1]for v in c if v['meter']),default=0)*units['pages']/2**20,2),delivered=sum(v['status']=='delivered'for v in p),held=sum(v['status']in ['invalid','unavailable or withheld']for v in p),compactions=cp[-1]['compactions'])
def calculate(runs):
 c={k:cost(t,runs['units'])for k,t in runs['trials'].items()}
 groups={}
 for g in ['U','W','R','all']:
  rows=[(k,v)for k,v in sorted(c.items())if g=='all'or k.startswith(g)]
  d={}
  for name in next(iter(c.values())):
   values=[[r[name]for k,r in rows if k.split('-')[1]==a]for a in ['NL','full']]
   need(all(len(v)==(18 if g=='all'else 6)for v in values),'pairing')
   dx=[b-a for a,b in zip(*values)]
   d[name]=[[min(v),st.median(v),max(v),sum(v)] for v in [*values,dx]]
  groups[g]=d
 return dict(byAgent=c,summary=groups)
if __name__=='__main__':
 s=json.dumps(calculate(load(study/'runs.json.gz')),ensure_ascii=False,indent=2,sort_keys=True)+'\n'
 if sys.argv[1:]==['--show']:print(s,end='')
 elif len(sys.argv)!=1 or s!=(study/'cost.json').read_text():raise ValueError('cost drift')
 else:print('costs verified')
