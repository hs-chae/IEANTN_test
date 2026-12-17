"""Run under python3 with assertions enabled. Exact sample construction."""
from fractions import Fraction as F
from math import prod, isqrt, comb
from itertools import combinations

assert __debug__
def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
def pool(a,b):
    # integers in (a,b], rational endpoints
    out=[]
    for p in range(int(a)+1,int(b)+1):
        if prime(p): out.append(p)
        if len(out)==9: return out
    raise ValueError
R=F(101,100)
T=11562
n=T*T
p,p2=pool(T,T*R),pool(T*R,T*R**2)
q,q2=pool(n/R,n),pool(n/R**2,n/R)
e=n.bit_length()-1
assert 2**e<=n<2**(e+1)
def test(S):
    forbidden=set(p+p2+q+q2)|S
    def choices(a,b):
        u=sorted(set(a)-S)
        if len(u)>=4: return list(combinations(u,4))
        return [tuple(u+[v]) for v in b if v not in S]
    pairs=0
    low=4097
    sample=None
    for P in choices(p,p2):
        for Q in choices(q,q2):
            pairs+=1
            z=F(prod(Q),128*prod(P))
            top=(z.numerator-1)//z.denominator
            assert top<z<=top+1
            # Count by striking multiples in [top-4095,top].
            ok=bytearray([1])*4096
            for s in forbidden:
                for j in range(top%s,4096,s): ok[j]=0
            low=min(low,sum(ok))
            f=top-ok.rindex(1) # worst surviving size
            assert 0<f<z and all(f%s for s in forbidden)
            # lower bound for sigma ratio ignoring g increment of filler
            ratio=(f/z)*(1+F(127,128*(2**(e+1)-1)))
            ratio*=prod(1+F(1,r*(r+1)) for r in P)
            ratio*=prod(F(r,r+1) for r in Q)
            assert ratio>1+F(35,100*n)
            if sample is None: sample=P,Q,f
    assert pairs>=70 and low>=485
    print(sorted(S), pairs, low, sample)
for S in (p[:6],q[:6],p[:5]+q[:1],[3,5,7,11,13,17]):
    test(set(S))

# Check the discrete band arguments for every possible deletion count vector.
def vectors(h,k):
    if k==0:
        yield ()
        return
    for d in range(min(9,h)+1):
        for tail in vectors(h-d,k-1): yield (9-d,)+tail
def last(v):
    return next(i for i in (1,2,3) if sum(v[:i])>=5)
assert min(comb(i,4)*comb(j,4) if min(i,j)>=4 else 9*comb(9,4)
           for i,j in vectors(6,2))==70
assert all(last(v[:3])+last(v[3:])<=5 for v in vectors(22,6))
