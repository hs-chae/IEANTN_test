"""Check endpoint and monotonicity margins of the W example. External theorem inputs
are stated in the report. This validates arithmetic, not the cited publications."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from envelope import Box,pi,F
def exp(x):return Box(x).fn('exp') if not isinstance(x,Box) else x.fn('exp')
def log(x):return Box(x).fn('ln') if not isinstance(x,Box) else x.fn('ln')
def test():
 out={}
 def bound(k,q,limit):
  if not q.h<F(limit):raise ValueError(k)
  out[k]=[str(float(q.h)),str(limit)]
 t=F('29.81');h=F(1,t**4)
 bound('high endpoint',exp(t),17*2**39)
 bound('psi',F('.94')*(1+Box(1+h).fn('sqrt')),'1.880001')
 bound('powers',(t+1)*(h/2+(t+1)/log(2)*(exp(-t/2)+h*exp(-t/6)/3)),'.0006')
 bound('half',F('1.880601')*t**4*exp(-t/2)+Box(h/(2*t)),'.5')
 bound('domain',exp(43)+exp(43)/43**4,10**19)
 bound('chi',pi/(3*10**12),'1.0472e-12')
 bound('extra powers at 36',F('1.256')*(1+exp(-6)+36/log(2)*exp(-9)),'1.4')
 u=F('1.0472e-12')
 for a,b,v in [(43,100,'.37'),(100,650,'.38'),(100,242,'.00719')]:
  bound('CH '+str(a)+' to '+str(b),(2*a**4+2)*116*exp(-F(a,2))+(2*b**4+2)*u,v)
 L=log(3*10**12);b=F(11,12)
 p=lambda x:F(8,3)*(1-x)
 q=lambda x:5-2*x
 d=lambda x:1-p(x)-q(x)/L
 if d(F(4,5)).l<=0:raise ValueError('density')
 v=2*(14*exp((p(b)-1)*L+q(b)*log(L))+5*L*L/(3*10**12))/d(b)
 bound('density',v,'.000344')
 bound('derivative',8*L/3+2*log(L)+(F(8,3)+2/L)/d(F(4,5)),92)
 t=230
 bound('bracket',exp(-F(7,60)*(t-92))+F(t,t-92),'1.667')
 bound('low',t**2*exp(-F(7,60)*t),'1e-6')
 bound('remainder',exp(-F(t,12))/2+4*exp(-F(11*t,12))+F('1.4')*exp(-F(5*t,12)),'1e-6')
 bound('scaled tail',(1+exp(-F(t,6)))*F('.000344')*F('1.667')+F('2e-6'),'.00060')
 for a,c in [(242,'.00719'),(400,'1.027e-7'),(4000,'5.29e-134')]:
  bound('W '+str(a),(2*a**4+2)*F('.00060')*exp(-F(a,12)),c)
 return out
if __name__=='__main__':print(json.dumps(test(),sort_keys=True,indent=1))
