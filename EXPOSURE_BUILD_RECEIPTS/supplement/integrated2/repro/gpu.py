"""Compare regenerated GPU artifacts, including last-place differences."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from accelerated import plans
def check():
 m=load(study/'masked.json.gz');d=study/'gpu'
 rows={};checks={}
 targets={'bb244da6':[4],'0e908081':[2,3,4],'6733ae64':[4]}
 for a,L in targets.items():
  for i in L:
   tag=a+'-'+str(i);r=load(d/(tag+'.json'))
   need(r['files']==m['dirs'][a][i-1] and r['alias']==a and r['j']==i and r['finished'] is True,'sources')
   need([(s['device'],s['cmd'])for s in r['steps']if s['exit']==0]==plans(a,i),'route')
   need(all(s['exit']==0 or 'Shared accelerator busy' in s['err'] for s in r['steps']),'failure')
   h=r['artifacts']
   for f in r['files']:
    if a=='0e908081'and re.fullmatch('g[0-9]+|fill.out|radius',f):need(r['files'][f]==h[f],'fused bands')
    if a=='bb244da6' and f in ('local.out','extra.out'):need(r['files'][f]==h[f],'probes')
   checks[tag]=len(r['steps'])
   if a=='bb244da6':
    for name in ['g'+c for c in 'abcdef']:
     b=(d/name).read_bytes();need(digest(b)==h[name],'unmasked table')
     orig=m['objects'][r['files'][name]].splitlines()
     changes=[]
     for j,(x,y) in enumerate(zip(orig,b.decode().splitlines(),strict=True),1):
      x=x.split();y=y.split()
      need(len(x)==len(y)==12 and x[:7]==y[:7],'structural mismatch')
      for n,(v,w)in enumerate(zip(x,y),1):
       if v!=w:changes.append((j,n,abs(F(v)-F(w))))
     rows[name]=dict(size=len(orig),changed=len(changes),largest=str(max([c[-1]for c in changes],default=F(0))),columns=sorted({n for j,n,e in changes}))
 return dict(rows=rows,steps=checks)
if __name__=='__main__':
 z=check()
 if sys.argv[1:]==['--show']:print(json.dumps(z,indent=1,sort_keys=True))
 else:need(len(sys.argv)==1 and z==load(study/'gpu-diff.json'),'numeric replay');print('All extra GPU routes and table comparisons reproduced')
