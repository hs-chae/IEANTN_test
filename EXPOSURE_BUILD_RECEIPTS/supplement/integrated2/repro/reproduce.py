"""All supplemental replay checks beyond the standard CPU and A-accelerator passes."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
import wider,split
from long import schedule
def norm(a,s):
 if a=='e46':return re.sub(r' [0-9]+\.[0-9]+ s$','',s,flags=re.M)
 if a in ('1ac','e16'):return re.sub(r' [0-9]+\.[0-9]+$','',s,flags=re.M)
 return s
def check():
 z=load(study/'masked.json.gz');d=study/'wider'
 x=load(study/'differences.json.gz')
 out={};seen=set()
 for k in list(wider.plans)+['6ca','967','fb1']:
  a,=[a for a in z['dirs'] if a.startswith(k)]
  long=k not in wider.plans
  r=load((study/'long' if long else d)/(a+'.json'));first=z['dirs'][a][3]
  need(a==r['alias'] and r['sources' if long else 'files']==first,'masked identity')
  extra=0
  trigger=k=='f96'
  if trigger:
   need(r['finished'] is False and len(r['steps'])==1 and r['steps'][0]['exit']==124 and r['steps'][0]['cmd']=='sh wide.sh','initial timeout')
   extra=r['steps'][0]['seconds']
   r=load(study/'split'/(a+'.json'))
   need(r['files']==first and r['alias']==a and all(r['artifacts'][j]==first[j] for j in ('g1','g42','g3','initial')),'regenerated split')
  if long:
   need(r['cmd']==schedule(a) and type(r['code'])is int and r['code']==0,'long replay '+a)
   if k=='6ca':
    for j in range(1,12):
     n='c'+str(j);need(r['artifacts'][n]==first[n],'block')
   seconds=r['seconds']
  else:
   need(r['j']==4 and r['finished'] is True and [v['cmd']for v in r['steps']if not v['exit']]==(split.plans if trigger else wider.plans)[k],'stages '+a)
   need(all(type(v['exit'])is int and (v['exit']==0 or 'Shared accelerator busy'in v['err']) for v in r['steps']),'device')
   for u,v in {'119':[('band.repeat','band.out')],'fdb':[('rebuilt','results'),('affcheck','affres')],'349':[('gpures','gpu1')]}.get(k,[]):
    need(r['artifacts'][u]==first[v],'regenerated')
   seconds=sum(v['seconds']for v in r['steps'])
  dif={}
  for n,h in r['artifacts'].items():
   if n in first and first[n]!=h:
    key=a+'/'+n;seen.add(key)
    raw=x[key];need(digest(raw.encode())==h,'new output')
    old=z['objects'][first[n]]
    dif[n]='timing' if norm(k,old)==norm(k,raw) else 'difference'
  out[a]=dict(variant='cpu' if long else 'gpu',timeout=extra,seconds=round(seconds,3),different=dif)
 port=study/'portable'
 files=sorted(port.glob('*.json'))
 need(len(files)==6,'standalone coverage')
 main=load(study/'recheck.json.gz')
 for f in files:
  a=f.stem.split('-')[1];v=load(f);w=main[a][-1]
  need(v['files']==w['files'] and v['cmd']==w['cmd'] and v['code']==0 and v['stdout']==w['stdout'],'portable '+a)
 need(seen==set(x),'unused')
 return out
if __name__=='__main__':
 z=check()
 if sys.argv[1:]==['--show']:print(json.dumps(z,indent=1,sort_keys=True))
 else:need(len(sys.argv)==1 and z==load(study/'supplement.json'),'mismatch');print('All extended routes and differences checked')
