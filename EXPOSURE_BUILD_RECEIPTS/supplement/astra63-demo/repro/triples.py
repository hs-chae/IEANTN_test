"""Exhaustive endpoint test of the autonomous triple method for the two prescribed levels."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb,gcd,prod,isqrt,ceil
import json
def check(x):
 if not x:raise ValueError('comparison failed')
def prime(n):return n>1 and all(n%p for p in range(2,isqrt(n)+1))
def trial():
 t=9968;n=t*t;r=Q(101,100)
 U=[p for p in range(t+1,int(r*t)+1) if prime(p)][:7]
 start=int(n/r)+1
 V=[p for p in range(start,start+1000)if prime(p)][:7]
 check(len(U)==len(V)==7 and V[-1]<=n and min(V)>max(U))
 rows=[]
 for boost,d,j,c in [(16,9,False,36),(8,100,True,26)]:
  w=d-sum(ceil(Q(d,p)) for p in [3,5,7,11])-14*int(j)
  k=min(comb(u,3)*comb(v,3)for u in range(3,8)for v in range(3,8)if u+v>=10)
  A=3/(r*r+r/t)+(1-Q(1,boost))/2;H=3*r+boost*d*r**6/t
  C=A-H-A*H/n
  check(C>Q(c,100) and (w*k if j else w)==(245 if j else 1))
  counts=[]
  for S in ([3,5,7,11],U[:4],V[:4],[3,U[0],V[-1],1000000007]):
   check(all(prime(s) for s in S))
   pool=set(S+(U+V if j else []));out=set();bad=prod(pool)
   for p in combinations([p for p in U if p not in S],3):
    for q in combinations([q for q in V if q not in S],3):
     P=prod(p);B=prod(q);end=(B-1)//(boost*P)
     factor=prod(1+Q(1,a*(a+1))for a in p)/prod(1+Q(1,a)for a in q)
     factor*=1+(1-Q(1,boost))/(2**n.bit_length()-1)
     for a in range(end-d+1,end+1):
      if gcd(a,bad)!=1:continue
      z=Q(boost*P*a,B)
      check(0<z<1 and gcd(z.numerator*z.denominator,prod(S))==1 and z*factor>1+Q(c,100*n))
      if j:check(z not in out)
      out.add(z)
   check(len(out)>=(245 if j else 1))
   counts.append(len(out))
  rows.append([boost,d,w,int(C*10**9),counts])
 return rows
if __name__=='__main__':print(json.dumps(trial()))
