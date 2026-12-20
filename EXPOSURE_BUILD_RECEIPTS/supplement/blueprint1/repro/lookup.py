"""Print only; never import a submitted source file. Select a checkpoint from the published objects."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
def show(agent,j,name):
 cases=load(study/'sources.json.gz')
 a=load(study/'verdicts.json')
 keys=[k for k,d in a.items()if k==agent or k.rsplit('-',1)[0]==agent or d['tag']==agent]
 need(len(keys)==1 and j in '1234' and len(j)==1,'agent ID and checkpoint')
 k=keys[0];d=cases['dirs'][k][int(j)-1]
 if name=='list':
  for p,h in d.items():print(h,p)
 elif name in ('L','R','A','challenge','decision','calls'):
  if name in ['L','R','A']:item=load(study/'reviews.json.gz')[k][name]['result']
  elif name=='challenge':item=load(study/'second.json.gz')['reports'][k]['result']
  elif name=='decision':item=a[k]
  else:item=[x for x in load(study/'runs.json.gz')['trials'][k]['calls'] if x['turn']==int(j)]
  print(json.dumps(item,ensure_ascii=False,indent=2))
 else:
  b=cases['objects'][d[name]].encode()
  need(digest(b)==d[name],'hash')
  sys.stdout.buffer.write(b)
if __name__=='__main__':show(*sys.argv[1:])
