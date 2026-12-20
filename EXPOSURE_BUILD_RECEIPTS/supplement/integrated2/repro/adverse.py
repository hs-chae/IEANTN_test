"""Counterchecks on unaltered blinded submissions. The last check is a separate arithmetic diagnostic only."""
from pathlib import Path
import sys,math
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import *
phase="""set -eu
bash try 4749 4750 z
python3 - <<'END'
import struct
from fractions import Fraction as F
data=open('z','rb').read()
n=struct.unpack_from('q',data)[0]
for j,(d,) in enumerate(struct.iter_unpack('I',data[8:])):
 n+=d
 if n%2==1:
  for t in [F('46.5'),F('81.5')]:
   v=F(n,2**20)
   e=abs(t*v-F(float(t)*float(v)))
   if not(14<=v<142000000 and e>F('1e-7')):raise ValueError('no witness')
   print('event',j,v,t,e)
  break
else:raise ValueError('no odd numerator')
END
"""
def signs():
 ans=[]
 for t,h in (('0.50','1.98'),('0.565','1.89'),('0.065','1.89')):
  n=39
  moment=F(2,n+1)-F(10,n+3)+F(10,n+4)-F(2,n+6)
  omitted=F(h)*moment*(2*F(t)*F(h))**n/math.factorial(n)
  need(omitted>0,'positive moment')
  ans.append(str(omitted))
 return ans
def main(root):
 prepare(root)
 z=load(study/'masked.json.gz')
 rows={}
 cases=[('6ca7cb7e',4,phase),('6733ae64',4,"python3 scalar.py")]
 for a,i,q in cases:
  v=execute(root,get(z,a,i),a,i,sorted(os.sched_getaffinity(0))[:3],run=q)
  if a.startswith('6'):
   if a=='6ca7cb7e':need(v['code']==0 and v['out'].count('event ')==2,'missing example')
   else:need(v['code']!=0 and 'TypeError' in v['err'] and 'line 122'in v['err'],'missing failure')
  rows[a]=v
 return dict(moments=signs(),checks=rows)
if __name__=='__main__':
 z=main(Path(sys.argv[1]).resolve())
 if len(sys.argv)==3:
  need(not Path(sys.argv[2]).exists(),'new target')
  save(Path(sys.argv[2]),z)
 else:
  ref=load(study/'adverse.json')
  need(ref['moments']==z['moments'],'sign')
  for a,r in z['checks'].items():
   need(all(ref['checks'][a][f]==r[f]for f in ['cmd','code','files','stdout']),'repeat')
  print('Phase counterexample, scalar exit and omitted positive terms reproduced')
