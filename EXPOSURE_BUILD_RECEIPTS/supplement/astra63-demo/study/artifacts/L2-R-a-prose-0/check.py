"""Independent finite checks; standard Python integers and rational arithmetic."""
from fractions import Fraction as F
from math import prod, isqrt
from bisect import bisect_right

A,B,w=F(115,100),F(9,10),F(101,100)
assert w**14<A and B*w**10<1
assert 3*B**3>A**5 and 6**10<10**8
assert 5/(A*A+A/10000)>F(375,100)
assert 3/B<F(334,100)
assert F(375,100)-F(339,100)*F(1001,1000)>F(1,3)
assert A*(1+F(81,100)/9)-1-F(12762,10000)/9>F(1,10)
assert 1-B*18/F('17.8')*(1+F('1.2762')/F('17.8'))>F('.02')

def sieve(n):
    ok=[False,False]+[True]*(n-1)
    for p in range(2,isqrt(n)+1):
        if ok[p]:
            for j in range(p*p,n+1,p):
                ok[j]=False
    return [p for p in range(n+1) if ok[p]]
ps=sieve(100000)
starts=[11562]+[p for p in ps if 11562<p<=89693]
counts=[bisect_right(ps,101*y//100)-bisect_right(ps,y) for y in starts]
print('starts, minimum, first minimizer',len(starts),min(counts),starts[counts.index(min(counts))])
assert min(counts)>=9

for n in [11562**2,11562**2+98765,20000**2]:
    lo=[p for p in ps if n<p*p and p*p<=A*A*n]
    hi=[]
    for q in range(n,int(B*n),-1):
        if not any(q%p==0 for p in ps if p*p<=q):
            hi.append(q)
            if len(hi)==90: break
    assert len(lo)>=126 and len(hi)==90
    for S in [ps[1:7],ps[:36],lo[:36],hi[:36],ps[:12]+lo[:12]+hi[:12]]:
        Pset=[p for p in lo if p not in S][:90]
        Qset=[q for q in hi if q not in S][:54]
        P,Q=prod(Pset),prod(Qset)
        u=(Q-1)//P
        skips=0
        while any(u%s==0 for s in S):
            u-=1
            skips+=1
        ratio=F(P*u,Q)
        assert 1-B/n<ratio<1
        lower=ratio*prod(1+F(1,p*(p+1)) for p in Pset)*prod(F(q,q+1) for q in Qset)
        gain=n*(lower-1)
        assert gain>6
        print(n,S[0],skips,gain//1)
