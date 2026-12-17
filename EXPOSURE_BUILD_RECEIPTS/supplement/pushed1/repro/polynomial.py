"""Independent scalar and series checks for the real-unit proof in d6e220 R1, R2 and R4."""
from fractions import Fraction as F
from math import factorial as fact,comb
import json
def need(v):
 if not v:raise ArithmeticError("proof check")
def ex(x):
 s=sum(x**j/fact(j)for j in range(170))
 r=x**170/fact(170)
 need(0<x<60)
 return s,s+2*r
def ei(n):
 # 0 < gamma + log(n) < 6 in these evaluations
 t=sum(F(n**k,k*fact(k))for k in range(1,170))
 a,b=ex(F(n))
 return t/b,(t+6+2*F(n**170,fact(170)))/a
def main():
 c=[sum(fact(j)*(comb(k,j)-fact(k-j))for j in range(k+1))for k in range(15)]
 need(c[:4]==[0]*4 and all(v>0 for v in c[4:]))
 # H0 + H0' - (H0+1/t)/(t(t-1)) <= 0. Compare with the nonnegative geometric series on the right.
 H={i+1:fact(i)-fact(i-1)for i in range(2,13)}
 R={i+6:v for i,v in enumerate(c[4:])}
 def comp(P,f,rhs):
  def g(i):return P.get(i,0)+(f-i+1)*P.get(i-1,0)
  for k in range(30):need(g(k)<=sum(rhs(i)for i in range(k+1)))
 comp(H,0,lambda i:H.get(i-2,0)+int(i==3))
 comp(R,1,lambda k:sum(v*H.get(k-i,0)for i,v in H.items()))
 def poly(L,t):return sum(F(v)/t**i for i,v in L.items())
 t=F(28);a,b=ei(28)
 need((1-1/t)*a-1/t>poly(H,t) and t*b<F('1.04'))
 need(ei(27)[0]/t-b*b>poly(R,t))
 # sqrt(e)<1.649 and pi>3.14. Bound the Schoenfeld transfer factor.
 need(ex(F(1))[1]<F('1.649')**2)
 need((F('1.649')+F('2.08')+t*t/(ex(t/2)[0]*8*F('3.14')))/(8*F('3.14'))<F('.15'))
 out={}
 for j,s in enumerate(['30.72','47.6','52.7','57.9','63.3','68.8','74.4','79.9','85.6','91.6']):
  t=F(s);u=t-1
  if j==0:
   need(ex(t)[1]<10*(1<<41))
   need(ex(F('43.7'))[1]<10**19)
   E=t**5*(F('1.95')+F('3.9')/u+F('19.5')/u**2)/u/ex(u/2)[0]
   need(15/t<F('.5'))
  else:E=F('.15')*t**6/ex(t/2)[0]
  gap=sum(F(v)/t**i for i,v in enumerate(c[4:])if i>j)-E
  need(gap>0)
  out[s]=int(gap*10**20)
 t=F('43.7')
 need(16/t<F('.5')and t**6*poly(R,t)-1>F('.15')*t**6/ex(t/2)[0])
 return dict(coeff=c[4:],lower_in_1e20=out)
if __name__=='__main__':print(json.dumps(main(),indent=2))
