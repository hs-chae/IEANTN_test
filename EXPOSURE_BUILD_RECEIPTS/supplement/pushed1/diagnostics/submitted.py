from math import *
from itertools import combinations
from bisect import bisect_right
from fractions import Fraction as F
H=2**20
a=bytearray([1])*(H+1)
for p in range(2,isqrt(H)+1):
 if a[p]:a[p*p::p]=bytes((H-p*p)//p+1)
ps=[p for p in range(2,H+1) if a[p]]
bs=sorted({p**k for p in ps[:bisect_right(ps,isqrt(H))] for k in range(2,22) if 197<=p**k<H}|{197,H})
def check(n,h,C,R):
 qs=ps[bisect_right(ps,n)-16:bisect_right(ps,n)][::-1]
 def f(p):
    t=p
    while t<=n:t*=p
    return (t-1)//(p-1)
 fs={p:f(p) for p in ps[:bisect_right(ps,isqrt(h)+120)] if p<qs[-1]}
 pp=sorted(fs,key=lambda p:p*fs[p]*log(p))[:13]
 W=set()
 for j in [3,4,2,5,6]:
    T=[]
    for k in range(2,min(2*j+3,len(pp))+1):
        for P in combinations(pp[:k+3],k):
            b=prod(P)
            if b>=n**j:continue
            d=prod(p*fs[p] for p in P)
            u=prod(p*fs[p]+1 for p in P)
            if (u-d)*n<=j*d:continue
            T.append((-(u-d)/d,b,d,u))
    T.sort()
    for Q in combinations(qs,j):
        M=prod(Q)
        D=prod(q+1 for q in Q)
        for _,b,d,u in T:
            if u*M*n<=d*D*(n+C):break
            y=(M-1)//b*b
            if u*y*n>d*D*(n+C):
                W.add(F(y,M))
                if len(W)>=R:return True
 print('fail',n,h,len(W),flush=True)
for n,h in zip(bs,bs[1:]):
 if n>=729:assert check(n,h,F(17,100),3)
def small(n,C,R):
 qs=ps[bisect_right(ps,n)-14:bisect_right(ps,n)][::-1]
 w=0
 for Q in list(combinations(qs,2))+list(combinations(qs[:9],3)):
    M=prod(Q)
    D=prod(q+1 for q in Q)
    for x in range(M-1,M-(n*n if n in [256,361] and len(Q)==3 else 6*n),-1):
        if gcd(M,x)!=1:continue
        z=x;d=u=1
        for p in ps:
            if p*p>z:break
            if z%p:continue
            t=p
            while t<=n:t*=p
            b=1
            while z%p==0:z//=p;b*=p
            d*=b*(t-1);u*=b*t-1
        if z>1:
            t=z
            while t<=n:t*=z
            d*=z*(t-1);u*=z*t-1
        if u*x*n>d*D*(n+C):
            w+=1
            if w>=R:return True
 print('miss',n,w)
for n in sorted({197,243,256,289,343,361,529,625}|{p for p in ps if 197<p<729}):small(n,F(17,100),3)
