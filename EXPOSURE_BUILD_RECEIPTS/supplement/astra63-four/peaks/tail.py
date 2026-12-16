"""Cover [20000,10^8) in integer blocks by exact divisor-ratio witnesses."""
from fractions import Fraction as F
from math import isqrt
import hashlib,json
def need(x):
 if not x:raise ArithmeticError
M=100000000
s=bytearray(b'\1')*(M+1)
s[0]=s[1]=0
for p in range(2,isqrt(M)+1):
 if s[p]:s[p*p::p]=bytes(1+(M-p*p)//p)
small=[p for p in range(2,3*isqrt(M)+1)if s[p]]
def tryblock(a,b):
 opts=[]
 for p in small:
  if p*p>9*b:break
  u=1
  while p*u<=b:u*=p
  if u>a:continue
  for _ in range(3):
   g=p*((p*u-1)//(p-1))
   opts.append((g*(p.bit_length()*32+(p*32>>(p.bit_length()-1))),p,g))
   u*=p
 opts.sort()
 X=Y=A=B=1
 r=a+1
 H=(a.bit_length()-1)*69;R=isqrt(b)+1
 best=None
 for i,(_,p,g) in enumerate(opts[:256]):
  A*=p;X*=g+1;Y*=g
  while B<A*a*241000000:
   r-=1
   while r>0 and not s[r]:r-=1
   need(r*r>9*b)
   B*=r;X*=r;Y*=r+1
  J=(B-1)//A-23999999
  num=a*(X*A*J-Y*B);den=Y*B
  if not best or num*best[1]>den*best[0]:best=(num,den,i+1,r)
  if 10*num>den and 10*H*num>10*R*den:break
 return best
a=20000;peak=0;steps=0;sig=hashlib.sha256()
low=F(10**8);idx=None
while a<M:
 b=min(M-1,a+a//200)
 n,d,k,q=tryblock(a,b)
 while b>a and 10*(a.bit_length()-1)*69*n<=10*(isqrt(b)+1)*d:
  b=(a+b)//2;n,d,k,q=tryblock(a,b)
 H=(a.bit_length()-1)*69;R=isqrt(b)+1
 if 10*n<=d or 10*H*n<=10*R*d:
  raise ArithmeticError((a,b,str(F(n,d)),k,q))
 v=F(H*n,100*R*d)
 if v<low:low=v;idx=(a,b,k,q)
 sig.update((str([a,b,k,q,n,d])+'\n').encode())
 steps+=1;peak=max(k,peak)
 a=b+1
print(json.dumps(dict(lower=str(low),range=idx,count=steps,peak=peak,sha256=sig.hexdigest()),indent=2))
