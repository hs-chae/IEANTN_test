"""Cross-check attribution records against access and immutable final files."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def check():
 z=load(study/'pathways.json');m=load(study/'mapping.json')
 t=load(study/'trace.json.gz');s=load(study/'sources.json.gz')
 r=load(study/'runs.json.gz')['trials']
 need(set(z)==set(m.values()) and len(z)==36,'coverage')
 for a,v in z.items():
  q=v['trial'];k=v['label']
  need(q.rsplit('-',1)[0]==k and m[k]==a and r[q]['arm']==k.split('-')[1],'assignment')
  need(v['vector']=='M1 '+('N2' if k[1]>'3'else 'N1')+' S0 B0 C1','primary classification')
  need(all(isinstance(v[x],str)and v[x].strip() for x in ('locator','mode','route','interpretation')),'descriptions')
  need(bool(v['network'])==k.endswith('-full'),'arm')
  for n,b in v['network'].items():
   i=t['names'].index(n)
   need(n.startswith('network/') and t['hashes'][i]==b['sha256'] and b['calls'] and b['calls']==[c['n']for c in t['calls'][q]if i in c['ids']],'read')
  need({'check.sh','Proof.md','Evidence.md'}<set(v['files']),'evidence')
  for n,h in v['files'].items():
   need(s['dirs'][q][7][n]==h==digest(s['objects'][h].encode()),'artifact')
 print('36 pathways cross-referenced')
if __name__=='__main__':check()
