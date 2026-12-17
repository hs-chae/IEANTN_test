"""Exact integer/rational regression tests. Run with /usr/bin/python3 (assertions on)."""
from fractions import Fraction as F
from math import prod, isqrt, gcd

def constants():
    d,A,B = F(101,100),F(115,100),F(111,100)
    assert d**14 <= A and d**10 <= B
    assert A**9 * B**5 < 6 and 6**5 < 9968
    assert A*(A+F(1,9968)) < F(4,3)
    assert F('6.75')-F('5.65')-F('6.75')*F('5.65')/9968 > 1
    assert 9968**4 > 80**5 and 9968**2 > 8**5
    assert F('2.72')**9 < 9968 and F('2.71')**19 > 9968**2
    for a,b,c,w in [(115,85,12,9),(111,89,8,17)]:
        # 1+log-offset denominators w-b/100 and w-1.112
        A,B,C,D = F(a,100),F(b,100),F(c,100),F('1.112')
        f = (A-1-C, B-A*D+C*(B+D), -C*B*D)
        assert f[0]>0 and 2*f[0]*w+f[1]>0 and (f[0]*w+f[1])*w+f[2]>0

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def occupancy():
    # real interval 9968 <= y <= 89693
    ps = [p for p in range(9969,100001) if prime(p)]
    for i,y in enumerate([9968]+ps):
        if y>89693:
            break
        assert 100*ps[i+6]<=101*y
    print("finite occupancy OK; initial seven",ps[:7])

def test(n,r,S):
    assert all(map(prime,S)) and len(S)<=3*r
    def select(start,step,count):
        out = []
        while len(out)<count:
            if start not in S and prime(start):
                out.append(start)
            start += step
        return out
    ps = select(isqrt(n)+1,1,9*r)
    qs = select(n,-1,5*r)
    assert (100*ps[-1])**2<=115**2*n and ps[-1]<qs[-1] and qs[-1]*111>100*n
    P,Q,R = prod(ps),prod(qs),prod(S)
    u = (Q-1)//P
    while u>0 and gcd(u,R)!=1:
        u-=1
    assert u>0 and (10*n-r)*Q<=10*n*P*u<10*n*Q
    # sigma(L/Q * P) / sigma(L), then multiply by u as a lower bound
    bound = u*prod(F(p*p+p+1,p+1) for p in ps)/prod(q+1 for q in qs)
    assert n*(bound-1)>r
    # count lower bound, exact comparison to n^(r/5)
    count = F(r*Q,10*n*P*(len(S)+1))-2**len(S)
    assert count**5>n**r
    print(n,r,len(S),"u =",u,"certified strength floor",int(n*(bound-1)))

if __name__=="__main__":
    constants()
    occupancy()
    N = 9968**2
    test(N,8,{3,5,7,11})
    test(N+1,8,{p for p in range(90) if prime(p)})
    test(N,10,{p for p in range(9969,11000) if prime(p) and p<10100}
        | {p for p in range(N-100,N+1) if prime(p)} | {2,2147483647})
