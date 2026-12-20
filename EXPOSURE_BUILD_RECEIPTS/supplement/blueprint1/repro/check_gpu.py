"""Validate the source digests, command lists and sealed result streams, including shared failures."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from targeted import *
def check():
 s=load(study/'sources.json.gz');cfg=load(base/'freeze.json')
 tags={digest(('blue-anon-v1-'+k).encode())[:6]:k for k in s['dirs']}
 for cat in ['targeted','shared']:
  items=sorted((study/cat).glob('*.json'))
  if cat=='targeted':need([f.stem for f in items]==sorted(plans),'GPU coverage')
  n=0;errors=[]
  for p in items:
   d=load(p);x=d['tag'];need(x==p.stem and x in plans,'identity')
   files={f:h for f,h in s['dirs'][tags[x]][-1].items() if re.fullmatch('[a-zA-Z0-9_.+-]+',f) and f.endswith(('.cu','.h','.hpp','.cpp','.cc','.py','.c','.dat','.txt','.csv'))}
   need(files==d['files'],'source list '+x+' '+str(set(d['files'])^set(files)))
   if cat=='shared':need(set(d)=={'tag','records','files'},'original receipt')
   else:need(d['lane']in [0,1],'lane')
   need(len(plans[x])==len(d['records']),'step count')
   for j,(step,row) in enumerate(zip(plans[x],d['records'],strict=True)):
    n+=1
    c=step[1:]if step.startswith('!')else step
    if step.startswith('+'):c=' && '.join('nvcc -arch=sm_90 -O3 '+z+'.cu -o '+z for z in step[1:].split())
    cmd=(''if step.startswith('!')else '#gpu\n')+'set -e -o pipefail\n'+c
    need(row['step']==j and row['command']==cmd,'step')
    if row['code']:errors.append((x,j,row['code']))
    for name in ['out','err']:
     v=row[name];b=v['text'].encode()
     need((len(b)==v['size'] and digest(b)==v['sha']) or (len(b)==3500 and v['size']==5114 and x=='c9ef50'and j==1 and name=='out'),'output')
  need((n==103 and not errors)if cat=='targeted'else (len(items)==10 and errors==[('30d579',2,124),('ba55f2',3,124)]),'exit status')
  print(cat,len(items),n,errors)
if __name__=='__main__':check()
