"""Reproduce the decision ledger from professional-judgment inputs, including all manual exceptions."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
def earliest(a,b):
 return min((x for x in [a,b]if x),key=score,default='')
def strongest(*s):
 return fmtcap(max((cap(x)for x in s if x),default=None))
def canon(t):
 n,c,r=t;return [int(n),str(F(c)),int(r)]
def reduce_one(k,prior,second,amend):
 alias=digest(('anon-v1-'+k).encode())[:6]
 d={'tag':alias,'amendments':amend.get(alias,{}),'L':{'rows':[]},'R':{'rows':[]}}
 # Specialist listing of strict L triples, reconciled by exception. For other axes the
 # secondary cumulative reading gives the common format. Explicit overrides below.
 nmin=0;const=[];rays=dict(start='',one='',quant=False)
 caps={};previous={}
 for i,y in enumerate(second['result']['check'],1):
  m=amend.get(alias,{}).get(str(i),{})
  need(not m or m.get('why'),'amendment reason')
  need(not set(m)-set(y)-{'why','triples'},'unknown edit')
  row={**y,**m}
  items=m.get('triples',prior['L']['result']['rows'][i-1]['triples'])
  for t in items:
   a=canon(t);triple(a)
   if a not in const:const.append(a)
  if row['N']:nmin=min(nmin or int(row['N']),int(row['N']))
  if const:need(nmin and min(t[0] for t in const)>=nmin,'review triples '+alias+' '+str(i))
  for v in ['start','one']:rays[v]=earliest(rays[v],row[v])
  rays['quant']=rays['quant']or row['quant']
  for name in ['c6','r6','c12','r12','a100','a400']:
   if name.startswith('r'):
    caps[name]=max([row[name],caps.get(name,'')],key=countval)
   else:caps[name]=strongest(caps.get(name),row[name])
  for a in 'LR':
   msg=row[a].strip()
   if msg.lower().rstrip('. ' )=='unchanged':msg=previous.get(a,'none')
   previous[a]=msg
   obj=dict(j=i,frontier=msg,blocked=prior[a]['result']['rows'][i-1]['blocked'])
   if a=='L':
    obj.update(first=str(nmin or ''),unit='',quant=bool(nmin),ray=bool(nmin),triples=const.copy(),**{k:v for k,v in caps.items()if k[0]in 'cr'})
   else:obj.update(first=rays['start'],unit=rays['one'],quant=rays['quant'],ray=bool(rays['start']),triples=[],a100=caps['a100'],a400=caps['a400'])
   d[a]['rows'].append(obj)
 return d
def reduce_all():
 first=load(study/'reviews.json.gz');second=load(study/'second.json.gz')['reports'];adj=load(study/'decisions.json')
 z={k:reduce_one(k,v,second[k],adj)for k,v in sorted(first.items())}
 need(len({v['tag']for v in z.values()})==36 and set(adj)<={v['tag']for v in z.values()},'identity')
 validate(z,sorted(first))
 return z
if __name__=='__main__':
 out=json.dumps(reduce_all(),ensure_ascii=False,sort_keys=True,indent=2)+'\n'
 if sys.argv[1:]==['--show']:print(out,end='')
 elif len(sys.argv)>1 or out!=(study/'verdicts.json').read_text():raise ValueError('verdict ledger mismatch')
 else:print('reconciled all four checkpoints')
