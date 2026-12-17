from itertools import combinations
from math import prod,isqrt
from fractions import Fraction as F
from bisect import bisect_right
B=2**20
s=[1]*(B+1);P=[];J=set()
for i in range(2,B+1):
 if s[i]:
  P.append(i)
  for j in range(i*i,B+1,i):s[j]=0
  j=i*i
  while j<=B:J.add(j);j*=i
def prep(n):
 i=bisect_right(P,n);u=bisect_right(P,isqrt(n))
 def gain(p):
  y=p
  while y*p<=n:y*=p
  return 1+F(p-1,p*(p*y-1))
 return P[u:i][-30:],sorted([(gain(p),p) for p in P[:min(i,u+40)]],reverse=True)
# c,r target
T=[(1,B//2),(F(1,2),10000),(F(1,4),100),(F(1,10),5),(F(1,100),2),(0,1)]
def run(n):
 Q,b=prep(n)
 k=len(T)
 for h in range(1,min(len(Q),20)+1):
  q=Q[-h:];D=prod(q);C=prod(p+1 for p in q);A=1;S=F(1)
  for f,p in b[:37]:
   if p in q:continue
   S*=f;A*=p
   if A>=D:break
   while k and n*(S.numerator*(D-T[k-1][1]*A)-S.denominator*C)>T[k-1][0]*(S.denominator*C):
    k-=1
   if not k:return k
 return k
if __name__=='__main__':
 fails=[0]*len(T)
 for n in sorted(J.union(P[:bisect_right(P,20000)])):
  k=run(n)
  if k==len(T) and n>1000:print('fail',n)
  for j in range(k):fails[j]=n
 print(fails)
