"""Independent threshold stress tests. Record bounds for a single point only."""
from fractions import Fraction as F
import math,json,sys,subprocess as sp,tempfile
from pathlib import Path
from functools import lru_cache
root=Path(__file__).resolve().parent
def need(b):
 if not b:raise ValueError('stress check')
@lru_cache(None)
def logunit(x):
 u=(x-1)/(x+1)
 need(0<=u<=F(1,3))
 s=sum(2*u**(2*k+1)/(2*k+1)for k in range(36))
 return s,s+2*u**73/(73*(1-u*u))
def logx(x):
 k=x.bit_length()-1;l,h=logunit(F(x,2**k));a,b=logunit(F(2))
 return l+k*a,h+k*b
def floor(q):return q.numerator//q.denominator
def bounds(lo,hi):
 m=10**15
 need(lo<=hi)
 return [floor(lo*m),-floor(-hi*m)]
def main():
 lo=sum(F(1,math.factorial(k))for k in range(40));hi=lo+F(2,math.factorial(40))
 pts=[38358837682,38358837683];ys=[floor(x/lo) for x in pts]
 need(ys==[floor(x/hi)for x in pts])
 keys=sorted(set(pts+ys+[10,10**6]))
 with tempfile.TemporaryDirectory()as tmp:
  exe=Path(tmp)/'count'
  sp.run(['g++','-O3','-Wall','-Werror','-std=c++17',root/'boundary.cpp','-o',exe],check=True)
  data=sp.check_output([exe],input='\n'.join(map(str,keys))+'\n',text=True)
  c={int(a):int(b)for a,b in (s.split()for s in data.splitlines())}
 need(c[10]==4 and c[10**6]==78498)
 edges={}
 for x,y in zip(pts,ys):
  l,h=logx(x);a=lo*x*c[y]/h-c[x]**2;b=hi*x*c[y]/l-c[x]**2
  need((b<0 if x==pts[0] else a>0))
  f=[z*t**6/x**2 for z in (a,b) for t in (l,h)]
  edges[x]=dict(arg=y,G=bounds(a,b),Y=bounds(min(f),max(f)))
 fac=math.factorial
 def coeff(k):return sum(math.comb(k,i)*fac(i)-fac(i)*fac(k-i) for i in range(k+1))
 v=[coeff(k) for k in range(25)]
 need(v[:5]==[0,0,0,0,1])
 return dict(pi=c,scale=10**15,edges=edges,formal_series=v)
if __name__=='__main__':print(json.dumps(main(),indent=2))
