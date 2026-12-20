"""Independent low half-count run. Each cell extends from one prime up to the next."""
from decimal import Decimal as D, localcontext
from math import isqrt
from fractions import Fraction as F
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bincheck import logbox
def need(c):
 if not c:raise ArithmeticError('low interval')
def certify():
 import numpy as np
 last=2**29;M=last+50000
 a=np.ones((M+1)//2,dtype=bool);a[0]=False
 for d in range(3,isqrt(M)+1,2):
  if a[d//2]:a[d*d//2::d]=False
 p=np.flatnonzero(a)*2+1
 start=80789791;i=int(p.searchsorted(start));end=int(p.searchsorted(last))
 need(list(p[[i,i+1,i+21]])==[start,80789867,80790539])
 a0,b0=logbox(start);a1,b1=logbox(80789867)
 need(start+start/a0**4<80790539<80789867+80789867/b1**4)
 need(40*b0**5<start and 80789867<42*a1**5)
 # Independent blocks. Lower and upper logs bracket all arguments, no floating point.
 tested=0
 def block(i,k):
  nonlocal tested
  lo,hi=int(p[i]),int(p[k])
  a,_=logbox(lo);_,b=logbox(hi)
  r=1+int(hi/(2*a**5));h=int(lo/b**4)
  need(k+r<=len(p))
  if np.all(p[i+r:k+r]-p[i:k]<=h):
   tested+=1;return
  need(k-i>1)
  j=(i+k)//2;block(i,j);block(j,k)
 for j in range(i+1,end,65536):block(j,min(j+65536,end))
 # Decimal.ln is correctly rounded. Test the two ends independently via
 # exact rational atanh (rather than trust the root approximation).
 with localcontext() as ctx:
  ctx.prec=80;z=D(start)
  for _ in range(25):z=80790539-z/z.ln()**4
  v=int(z*10**45);w=10**45
  for t in [v,v+1]:
   x=F(t,w);u=(x-2**26)/(x+2**26)
   s=sum(F(2,j)*(u**j+F(26,3**j)) for j in range(1,151,2))
   b=s+F(27*9,4*151*3**151)
   need(x+x/s**4<80790539 if t==v else x+x/b**4>80790539)
 return dict(cells=end-i-1,blocks=tested,last=[int(p[end-1]),int(p[end])],bracket=[v,v+1],scale=w)
if __name__=='__main__':print(json.dumps(certify(),sort_keys=True))
