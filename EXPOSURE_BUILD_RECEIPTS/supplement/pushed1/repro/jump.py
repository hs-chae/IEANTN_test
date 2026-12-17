"""Independently bound the one-sided limits at the conjectured sharp unit jump."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from boundary import *
def jump():
 q=121885167413; a=331318235737
 with tempfile.TemporaryDirectory()as tmp:
  exe=Path(tmp)/'count'
  sp.run(['g++','-O3','-Wall','-Werror','-std=c++17',root/'boundary.cpp','-o',exe],check=True)
  data=sp.check_output([exe],input=f'{q-1}\n{q}\n{a}\n{a+1}\n',text=True)
  c={int(u):int(v)for u,v in (s.split()for s in data.splitlines())}
 need(c[q]==c[q-1]+1 and c[a]==c[a+1]==13001277871)
 e=sum(F(1,math.factorial(j))for j in range(40));E=e+F(2,math.factorial(40))
 need(a<e*q<E*q<a+1)
 # Evaluate both one-sided expressions at x=e*q, t=1+log q.
 l,h=logx(q);l+=1;h+=1
 left=h**5*c[q-1]/q-l**6*c[a]**2/(E*q)**2
 right=l**5*c[q]/q-h**6*c[a]**2/(e*q)**2
 # On [e*q,a+1], exQ-P²log(x)-x²/log(x)^5 is strictly increasing.
 need(e*c[q]-F(c[a]**2,a)-F(2*(a+1),l**5)>0)
 need(left<1<right)
 return dict(pi=c,scale=10**15,jump=bounds(e*q,E*q),left_upper=bounds(left,left)[1],right_lower=bounds(right,right)[0])
if __name__=='__main__':print(json.dumps(jump(),sort_keys=True,indent=2))
