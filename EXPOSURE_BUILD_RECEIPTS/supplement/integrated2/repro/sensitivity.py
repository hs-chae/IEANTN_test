"""Sensitivity, always reported independently of the conservative masked primary decision."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from contrast import *
def run():
 mp=load(study/'mapping.json')
 alt=load(study/'alternative.json')
 orig=load(study/'scores.json');r=load(study/'reviews.json.gz')
 ps=load(study/'packets.json')
 need(set(alt)==set(orig)==set(r)==set(mp.values()),'sensitivity')
 for a,task in ps.items():
  need(len(alt[a])==4 and all(t['values']==(r[a]['X']['rows'][i] if task[1]=='A'else orig[a][i])['values']for i,t in enumerate(alt[a])),'reader values')
 z={}
 for g in 'UWR':
  ids=[g+str(i)for i in (1,2,3)]
  subset={k:h for k,h in mp.items()if k[:2]in ids}
  z[g+'A']=[compare({k:list(map(num,alt[h][i]['values']))for k,h in subset.items()},'A',ids)for i in range(4)]
 return z
if __name__=='__main__':
 z=run()
 if sys.argv[1:]==['--show']:print(json.dumps(z,indent=1,sort_keys=True))
 else:need(len(sys.argv)==1 and z==load(study/'sensitivity.json'),'sensitivity drift');print('Secondary reader interpretation checked separately')
