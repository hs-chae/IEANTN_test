"""Independent substitution of the written formulas of blinded submission 6733ae64. No edit to participant files."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from analytic import expneg,up
from extremes import logcert
def log(x):
 x=F(x)
 return logcert(x.numerator,64)[0]-logcert(x.denominator,64)[1],logcert(x.numerator,64)[1]-logcert(x.denominator,64)[0]
def check():
 t=81;a=F('1.099');d=F('.000006')
 u=F(t,2)-log(t)[0]+log(a)[1]
 r=F('.55')+(u*u+F('1.232')*u+F('1.74')+t/a)/F('6.28318')-F('56.96')
 e=expneg(F(t,2));w=t**9*e
 # upper value for exp(10) by Taylor with geometric bound
 import math
 e10=sum(F(10**i,math.factorial(i))for i in range(60))+2*F(10**60,math.factorial(60))
 c=t*e*(2*e10+F('.2')+10*e10/120)+(F('.094')+F('1.242')*5/2)/t
 m=F('.047')+2*e+3*d
 p2=w*(r+1+d+c);m2=w*(r+1+m)
 need(p2<F('66.637285340') and m2<F('66.640193049'),'endpoint')
 for x,h,g in [(20,'.86','.0286'),(31,'.93','.0286'),(43,'.94','.0213')]:
  for b in [F(0),F('.55')]:
   need(1-F(h)-(1+b/x)*F(g)-F('.008')*b/x-2*b/x-F('2.20')*expneg(F(x,4))-F('1e-9')>(F('.004')if b else F('.038')),'switch')
 def lt(x,n):
  return sum(F(x)**i/math.factorial(i) for i in range(240))+2*F(x)**240/math.factorial(240)<n
 need(lt(31,32*10**12)and lt(43,512*10**16)and lt(20,5*10**10)and expneg(20)<F(1,10**6),'pieces')
 need(1-F('.81')-F('.0463')-F('2.2')/31-F('1e-9')>F('.07'),'last margin')
 q=F('43.772')
 need(lt(q/2,5*10**9)and lt(q/2,q**9/184000)and expneg(q)<F(1,10**19),'endpoints')
 return [str(-(-x.numerator*10**9//x.denominator))+'e-9'for x in (p2,m2)]
if __name__=='__main__':print(check())
