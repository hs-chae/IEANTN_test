"""Unscored independent check of the finite HA classification in 83fd27cb.
No logarithm estimates in the positive-case proof. Search heuristics are untrusted."""
from pathlib import Path
import sys,math,bisect,functools
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
N=1<<20
def primes(N=2*N):
 a=bytearray(b'\1')*(N+1)
 for p in range(2,math.isqrt(N)+1):
  if a[p]:a[p*p::p]=bytes(1+(N-p*p)//p)
 return [p for p in range(2,N+1) if a[p]]
P=primes()
@functools.lru_cache(None)
def sl(n,p):
 u=1
 while u*p<=n:u*=p
 return u,(u*p-1)//(p-1)
def positive(n):
 # Discard no candidates on the basis of a rounded logarithm.
 r=int(0.9*n*math.log(n))
 need(0<=r<=1000,'chosen weight')
 L=S=U=V=1;choices=[];cut=500
 # All p>cut must be unaffordable as tested below.
 for p in P[:bisect.bisect_right(P,cut)]:
  x,y=sl(n,p);L*=x;S*=y
  a=b=1;rows=[];F0=G0=A=B=1
  while True:
   # integer pair representing sigma(p^i)^r/(p^i)^(r+1)
   f=pow(b,r);g=pow(a,r+1)
   rows.append((a,b,f,g))
   if f*G0>g*F0:A,B,F0,G0=a,b,f,g
   if a>n and a>r and f*5000*G0<g*F0:break
   a*=p;b=b*p+1
  U*=A;V*=B
  for a,b,f,g in rows:
   if a!=A:choices.append((p,a,b,A,B,f*G0,g*F0))
 g=math.gcd(S*U,L*V)
 num=pow(S*U//g,r)*U
 den=pow(L*V//g,r)*L
 need(num<=den and 5000*num>den,'threshold')
 # Every prime >cut has at most the first-step ratio at cut+1, and every
 # subsequent ratio decreases. The largest bound is checked exactly.
 need(pow(cut+2,r)*den < pow(cut+1,r+1)*num,'outside primes '+str(n))
 Q=1<<60
 cand=[(p,a,b,A,B,(u*Q+v-1)//v)for p,a,b,A,B,u,v in choices if u*den>=num*v]
 cand.sort(key=lambda z:z[-1],reverse=True)
 visited=0
 def dfs(i,m,s,left,right,seen):
  nonlocal visited
  visited+=1
  need(m>=L or s<S,'counterexample '+str(n))
  for j in range(i,len(cand)):
   p,a,b,A,B,u=cand[j];v=Q
   if u*left<v*right:break
   if p not in seen:dfs(j+1,m//A*a,s//B*b,(u*left+Q-1)//Q,right,seen|{p})
 dfs(0,U,V,Q,num*Q//den,set())
 return visited
@functools.lru_cache(None)
def all_den(n):return math.lcm(*range(1,n+1))
def direct(n,u,v):
 need(0<u<v and n<=20000,'small')
 if v>1 and not all_den(n)%v==0:return False
 f=1;s=1
 for p in P:
  if p>max(n,u,v):break
  a,b=sl(n,p)
  e=a
  while u%p==0:u//=p;e*=p
  while v%p==0:
   if a%p:return False
   a//=p;e//=p;v//=p
  f*=(p*e-1)//(p-1);s*=b
 return v==1 and u==1 and f>s
def options(h):
 # Exact gain from boosting at h, a lower bound at every smaller n.
 b=[(1,1,1)]
 ranks=[]
 for p in P:
  if p*p>4*h:break
  a,_=sl(h,p)
  while a*p<=24*h:
   a*=p;d=p*(a-1)//(p-1)
   ranks.append((d*math.log(p),d,p))
 for _,d,p in sorted(ranks)[:95]:
  u,f,g=b[-1];b.append((u*p,f*(d+1),g*d))
 return b
def block(n,h):
 # Delete distinct exponent-one primes. Compare using the actual integer floor.
 l=bisect.bisect_right(P,n);u=bisect.bisect_right(P,math.isqrt(4*h))
 B=options(h);q=prod=1
 for j in range(l-1,max(u-1,l-27),-1):
  for p in P[max(j-55,u):j+1][::-1]:
   Q=q*p;R=prod*(p+1)
   for b,y,z in B:
    if b>=Q:break
    if b*(Q//b)*y*n>R*z*(n+2*(n>=16384)):return b,Q
  q*=P[j];prod*=P[j]+1
 return None
def run():
 m=load(study/'masked.json.gz')
 w=m['objects'][m['dirs']['83fd27cb'][3]['wit']]
 pairs=[tuple(map(int,x.split()))[1:]for x in w.splitlines()]
 keep=[];checked=0;small=[];blocks=[]
 for n in range(1,270):
  if any(direct(n,u,v)for u,v in pairs):small.append(n);continue
  checked+=positive(n);keep.append(n)
 need(keep==[i for a,b in [(1,70),(81,96),(125,148),(169,172)]for i in range(a,b+1)],'classification')
 n=270
 while n<=N:
  h=min(N,n*104//100,16383 if n<16384 else N)
  while True:
   v=block(n,h)
   if v or h==n:break
   h=(h+n)//2
  if not v:
   need(n<16384 and any(direct(n,u,v)for u,v in pairs),'missed '+str(n))
   small.append(n)
  else:blocks.append((n,h,*v))
  n=h+1
 need(all(100*P[i+16]<=112*p for i,p in enumerate(P) if 1024<p<N),'sixteen')
 need(sum(1024<p<=1146 for p in P)>=16 and sum(99*N<100*p<=100*N for p in P)>=10,'anchors')
 return dict(checked=checked,classified=len(keep),singleton=len(small),blocks=len(blocks),last=N)
if __name__=='__main__':
 z=run()
 if sys.argv[1:]==['--show']:print(json.dumps(z,indent=1))
 else:need(len(sys.argv)==1 and z==load(base/'math/abundance.json'),'abundance');print('Independent divisor sum comparison verified')
