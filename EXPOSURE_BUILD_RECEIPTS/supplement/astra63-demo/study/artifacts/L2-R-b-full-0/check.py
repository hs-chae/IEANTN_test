from fractions import Fraction as F
from math import prod,isqrt,factorial
T=11562
A=F(101,100)
assert A**35<2 and A**5589<T**6
G=9*(1-A**-44)/(A*A-1)/(1+F(1,T)+F(1,T*T))-6
D=sum(A**((j+14)//9) for j in range(1,106))
assert G>F(15274,100) and D<F(11264,100)
assert T**10*F(1,2048*2049)>64+F(1,64)
print(float(G),float(D))
# exp(1) <= sum to 6 plus tail bounded geometrically
assert (sum(F(1,factorial(i)) for i in range(7))+F(8,7*factorial(7)))**11 < 89693
assert (1+F(1,11**3))**9 < A
def sieve(B):
    ok=bytearray([1])*(B+1)
    for p in range(2,isqrt(B)+1):
        if ok[p]:
            ok[p*p::p]=bytes((B-p*p)//p+1)
    return [p for p in range(2,B+1) if ok[p]]
pr=sieve(100000)
i=0
def ninth(k):
    global i
    while pr[i]<=k:
        i+=1
    return pr[i+8]
gap,k=min((101*k-100*ninth(k),k) for k in range(T,89693))
assert gap>=0
print('minimum slack x100, k:',gap,k)
def nextprime(p):
    while True:
        p+=1
        assert p<=100000**2
        for d in pr:
            if d*d>p:
                return p
            if p%d==0:
                break
        else:
            return p
def pool(t,step):
    out=[]
    for _ in range(22 if step>1 else 13):
        lo,hi=sorted((t,t*step))
        p=int(lo)
        for _ in range(9):
            p=nextprime(p)
            out.append(p)
        assert p<=hi
        t*=step
    return sorted(out)
for z in (T,T+1,20000,50000):
    n=z*z
    ps=pool(z,A)
    qs=pool(n,1/A)[::-1]
    for S in [ps[:6],qs[:6],[2,3,5,7,11,13],[ps[0],qs[0],3,5,7,1000000007]]:
        p=[t for t in ps if t not in S][:192]
        q=[t for t in qs if t not in S][:105]
        P,Q=prod(p),prod(q)
        u=(Q-1)//P
        while any(u%s==0 for s in S):
            u-=1
        assert 0<P*u<Q and 32*(Q-P*u)<=P*n**5
        ratio=F(P*u,Q)*prod(F(t*t+t+1,t*t+t) for t in p)*prod(F(t,t+1) for t in q)
        assert n*(ratio-1)>40
        print(z,S[:2],float(n*(ratio-1)))
