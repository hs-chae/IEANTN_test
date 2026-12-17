# Python 3. No optimization (-O); assertions are the checks.
from math import prod
from fractions import Fraction as F
from bisect import bisect_right
for k in range(59,65):
    B=F(sum((i+10)//7 for i in range(1,2*k+1)),100)
    assert B<=F(206*k,1000) and B+F(73*(k+1)+1200,1000)<=F(4*k,13)
    print(k,B)
x=9968
n=x*x
# Sieve selected intervals by trial factors 2 through sqrt(n).
def primes(a,b):
    mask=bytearray([1])*(b-a+1)
    for i in range(2,x+1):
        start=max(i*i, (a+i-1)//i*i)
        if start<=b:
            mask[start-a::i]=bytes((b-start)//i+1)
    return [a+i for i,t in enumerate(mask) if t]
small=primes(x+1,2*x)
pool=primes(4*n//5+1,n)
for S in [small[:4],pool[-4:],small[:2]+pool[-2:]]:
    p=[a for a in small if a not in S][:118]
    P=prod(p)
    # heuristic target ratios, exact certificate below
    pairs=[]
    used=set(S)
    w=20/n
    h=-10
    for i in range(60):
        while pool[h] in used: h-=1
        b=pool[h]
        if w>=.78:
            pairs.append((b,b))
            used.add(b)
            continue
        a=pool[bisect_right(pool,b/(1+w*.90))-1]
        while a in used: a=pool[pool.index(a)-1]
        assert b not in used and a<b
        used.update([a,b])
        pairs.append((a,b))
        if w<.78: w+=b/a-1
    D=prod(a for a,b in pairs)
    j=0
    while P<<j<D: j+=1
    # Reduce the all-upper product while staying strictly above target.
    D=prod(b for a,b in pairs)
    q=[]
    for a,b in reversed(pairs):
        if D//b*a>P<<j:
            D=D//b*a
            q.append(a)
        else: q.append(b)
    assert len(set(p+q+S))==182 and D==prod(q)>P<<j
    # exact divisor-sum ratio, including the 2 part
    e=n.bit_length()-1
    R=F(2**(e+j+1)-1,2**(e+1)-1)
    for a in p: R*=F(a*a+a+1,a+1)
    for b in q: R/=b+1
    print(S,j,'floor scaled gain:',int(n*(R-1)))
    assert 5*n*(R-1)>23
