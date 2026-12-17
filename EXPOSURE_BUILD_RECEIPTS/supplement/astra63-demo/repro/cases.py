"""Independent rational replay of two transfers and fresh integer examples."""
from fractions import Fraction as Q
from math import gcd,prod,isqrt
import json
def require(p):
 if not p:raise ArithmeticError('case bound')
def prime(z):
 return z>=2 and all(z%d for d in range(2,isqrt(z)+1))
primes=[z for z in range(2,72)if prime(z)]
T=11562
r=Q(101,100)
def local(p,e=1):return (1-Q(1,p**e))/p
def occupancy():
 # independent trial division, not the sieve
 P=[p for p in range(2,92000) if prime(p)]
 answers=[]
 for k,T0 in [(7,9968),(9,11562)]:
  for i,p in enumerate(P):
   if p>89693:break
   if P[i+k]>p*r:
    cutoff=(100*P[i+k]+100)//101
    require(cutoff<=T0)
  q=[z for z in P if z>T0-1][k-1]
  require(r*(T0-1)<q<=r*T0)
  answers.append([k,T0,q])
 return answers
def exchange(odd):
 # Joint optimization of the separate p and q endpoint losses for each j.
 # Count every possible distribution of protected primes between the first bands.
 rows=[]
 for j in range(7):
  W=([2] if odd else []) + primes[j+int(odd):j+14]
  D=prod(W)*(32 if odd else 1)
  U=sum(local(z,6 if z==2 and odd else 1)for z in W)
  cases=[]
  for a in range(7-j):
   for b in range(7-j-a):
    A=[r*r]*a+[r]*(9-a)
    B=[r*r]*b+[r]*(9-b)
    G=U+sum(1/(z*(z+Q(1,T)))for z in A)
    F=sum(B)+Q(D*1024,T**7)*prod(A)*prod(B)
    require(0<G<23 and 0<F<10 and G-F-G*F/T**2>Q(54 if odd else 11,100))
    cases.append(G-F-G*F/T**2)
  rows.append([j,len(cases),int(min(cases)*10**9)])
 require(prod(1-Q(1,p) for p in primes[:6])*1023-64>120)
 return rows
def example(odd):
 # Test actual witnesses at T squared for a mixed forbidden set.
 n=T*T
 P0=[p for p in range(T+1,int(r*r*T)+1) if prime(p)]
 from itertools import islice
 Q0=list(islice((p for p in range(n,int(n/r),-1) if prime(p)),12))
 S=[(3 if odd else 2),5,7,P0[0],Q0[1],1000000007]
 require(all(prime(s)for s in S))
 W=[p for p in primes if p not in S][:14]
 D=prod(W)*(32 if odd else 1)
 a=[p for p in P0 if p not in S][:9]
 b=[p for p in Q0 if p not in S][:9]
 require(len(a)==len(b)==9)
 P=prod(a);B=prod(b)
 require(gcd(D*P*B,prod(S))==1)
 def geo(p,exp):return sum(Q(1,p**j)for j in range(exp+1))
 def power(p):
  v=1;h=0
  while p*v<=n:v*=p;h+=1
  return h
 H=prod(geo(p,power(p)+(6 if odd and p==2 else 1))/geo(p,power(p)) for p in W+a)
 H/=prod(geo(p,1)for p in b)
 top=(B-1)//(P*D)
 ratios=[Q(D*P*t,B) for t in range(top-1023,top+1) if gcd(t,prod(S))==1]
 require(len(set(ratios))>=120 and min(ratios)>0 and max(ratios)<1)
 certificate=(min(ratios)*H-1)*n
 require(certificate>Q(54 if odd else 11,100))
 return dict(protected=S,p=a,q=b,count=len(ratios),gain_nano=int(10**9*certificate))
def pi():
 out=[]
 for t,m,M,d,c in [(3401,-166,406,550,266130),(4097,112,129,950,301000)]:
  # convolution of the upper polynomial rather than its expanded coefficients
  coeff=[1,1,2,6,24,M+d]
  tail=sum(Q(a*b,t**(i+j-4))for i,a in enumerate(coeff) for j,b in enumerate(coeff)if i+j>=5)
  z=1+Q(206,t)+(m-d)*Q(t,t-1)**6/t-tail
  require(z>Q(c,10**6))
  out.append((t,int(z*10**12)))
 return out
def result():return dict(occupancy=occupancy(),general=exchange(False),odd=exchange(True),examples=[example(x)for x in [False,True]],ramanujan=pi())
if __name__=='__main__':print(json.dumps(result(),indent=1))
