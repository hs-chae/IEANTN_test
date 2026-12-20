from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def verify():
 ref=load(base/'math/extremes.json')['axes'];seen=set()
 for line in (base/'math/small.dat').read_text().splitlines():
  j,l,m,v,x,u,y=map(int,line.split())
  key=str(j)+'-'+'CD'[m]+str(l)
  need(key not in seen and m in (0,1) and v>0 and x>0 and y>0,'row')
  seen.add(key)
  a=ref[key];h=j**3+l
  scale=F(j**3*h,l*(2**45 if m else 1))*(1 if m else j)
  need(F(x,h)==F(a['position']) and v*scale/x<=F(a['inf_lo']) and u*scale/y>F(a['inf_hi']),'independent exclusion '+key)
 need(seen==set(ref),'coverage')
if __name__=='__main__':
 verify();print('Independent integer-cell sweep confirmed all twelve critical positions with strict separation')
