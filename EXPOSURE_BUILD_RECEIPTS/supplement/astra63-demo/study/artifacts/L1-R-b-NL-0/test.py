"""Run with python3 test.py (assertions enabled). No external modules."""
from fractions import Fraction as F
from math import comb, isqrt, prod

def bound(b, K, T, s, u, v, h, r):
    """Rational b, integral other parameters. Returns c floor-bound (rational)
    and witness count, conditional on occupancy. Requires 2r-h >= 2."""
    assert b > 1 and K >= 1 and T >= 2 and s >= 0
    assert min(u,v,h,r)>0 and 2*r-h>=2
    B,C = b**u,b**v
    D=(s+1)*(2**s+K*(u+v))
    assert B*C<T and D<=T and h<=K*u-s and r<=K*v-s
    # E is nonincreasing in x; H increases but H <= h
    E=D*C**r*B**h/T**(2*r-h-2)
    assert E<T*T
    c=h/(B**2+B/T)-r*C-E-(E+r*C)*h/T**2
    assert c>=0
    return c,comb(K*u-s,h)*comb(K*v-s,r)

def factors(t):
    assert t>0
    p=2
    while p*p<=t:
        while t%p==0:
            yield p
            t//=p
        p+=1
    if t>1:
        yield t

def prime(t):
    return t>=2 and next(factors(t))==t

def exponent(p,n):
    e=0
    while n>=p:
        n//=p
        e+=1
    return e

def witness(n,S,offset):
    """Concrete benchmark only. offset=0,1 chooses adjacent slices."""
    assert n>=9968**2 and len(S)<=4 and all(prime(p) for p in S)
    b=F(101,100)
    def take(k,seq):
        a=[]
        for p in seq:
            if p not in S and prime(p):
                a.append(p)
                if len(a)==k:
                    return a
        raise AssertionError
    U=take(45,range(isqrt(n)+1,n))
    V=take(24,range(n,1,-1))
    assert U[-1]**2<=n*b**14 and V[-1]*b**4>n
    A=U[offset:offset+39]
    B=V[offset:offset+21]
    P,Q=prod(A),prod(B)
    t=(Q-1)//P
    while any(t%p==0 for p in S.union(U,V)):
        t-=1
    assert Q-465*P<=P*t<Q
    # m=L*P*t/Q; verify directly by changed local factors
    change={p:1 for p in A}
    for p in B:
        change[p]=-1
    for p in factors(t):
        change[p]=change.get(p,0)+1
    assert S.isdisjoint(change)
    ratio=F(1)
    for p,j in change.items():
        e=exponent(p,n)
        assert e+j>=0
        ratio*=F(p**(e+j+1)-1,p**(e+1)-1)
    assert n*(ratio-1)>F(51,5)
    return F(P*t,Q),n*(ratio-1)

if __name__=='__main__':
    if not __debug__:
        raise ValueError("requires assertions")
    for s in (4,5):
        c,count=bound(F(101,100),7,9968,s,7,4,39,21)
        print("s, floor(1000 c), count:",s,c*1000//1,count)
        assert c>F(51,5) if s==4 else c>8
    for n in (9968**2,9968**2+1,10007**2,10**10+19):
        S={2,3,next(p for p in range(isqrt(n)+1,n) if prime(p)),
           next(p for p in range(n,1,-1) if prime(p))}
        a=witness(n,S,0)
        b=witness(n,S,1)
        assert a[0]!=b[0]
        print(n,sorted(S),a[1]//1,b[1]//1)
