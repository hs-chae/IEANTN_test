"""Exact checks and compact witnesses. Run with python3 check.py, without -O."""
from fractions import Fraction as R
from math import isqrt, prod
from bisect import bisect_right

T = 11562
N = T*T
U, V = R('1.139'), R('1.083')

def constants():
    b = R('1.01')
    assert N == 133679844 and b**13 < U and b**8 < V and U*V < 2
    assert U**110*V**59 < 200000000
    assert R('84.7')*(U**2+U/T) < 110 and 59*V == R('63.897')
    assert R('84.7')-R('64.4')*(1+R(110,10**8)) > 20
    assert R(N,3200000000)-R(128,N*N) > R(1,25)
    u,v = R(6,5), R(11,10)
    assert R('2.8')**9 < T < R('2.7')**10
    assert R(1,5)-(1+u)*4/81 > R('0.09') > R('1.03')*13/160
    assert 1-1/v-R(8,289) > R('0.06')
    assert u*u+u/T < R('1.441') and R('1.441')*R('6.93') < 10
    assert R('6.93')-R('6.7')*(1+R(1,100000)) > R(1,5)
    assert u**10*v**6 < 12 and T**5 > 80*12**7
    print('constant checks passed')

def occupancy():
    ok = [False,False]+[True]*99999
    for d in range(2,317):
        for j in range(d*d,100001,d):
            ok[j] = False
    ps = [i for i in range(100001) if ok[i]]
    def count(y):
        return bisect_right(ps,101*y//100)-bisect_right(ps,y)
    result = min((count(y),y) for y in range(T,89693))
    print('minimum occupancy, first y:', result)
    assert result[0] >= 9
    assert (1+R(1,11**3))**9 < R(101,100) and R('2.8')**11 < 89693

def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))

def take(seq,S,r):
    out = []
    for p in seq:
        if p not in S and prime(p):
            out.append(p)
            if len(out)==r:
                return out
    raise ValueError('not enough primes')

def witness(n,S):
    # S supplied as a set of <=7 primes (primality of S is a precondition).
    assert n>=N and len(S)<=7
    ps = take(range(isqrt(n)+1,isqrt(1139**2*n)//1000+1),S,110)
    qs = take(range(n,1000*n//1083,-1),S,59)
    P,Q = prod(ps),prod(qs)
    a = (Q-1)//P
    while any(a%s==0 for s in S):
        a -= 1
    return ps,qs,a

def verify(n,S,ps,qs,a):
    # lower bound on n*(sigma(m)/sigma(L)-1), m represented by L*a*P/Q
    assert len(ps)==110 and len(qs)==59 and len(set(ps+qs))==169
    assert all(prime(p) and p not in S and n<p*p and p<=n for p in ps+qs)
    assert all(a%s for s in S)
    z = R(a*prod(ps),prod(qs))
    assert 1-R(1,2*n) < z < 1
    z *= prod(1+R(1,p*(p+1)) for p in ps)*prod(R(q,q+1) for q in qs)
    assert n*(z-1)>20
    return int(n*(z-1))

if __name__=='__main__':
    assert __debug__
    constants()
    occupancy()
    for n in (N,N+1,2*N-1,10**9):
        p,q,_ = witness(n,set())
        for S in (set(),{2,3,5,7,11,13,17},set(p[:7]),set(q[:7]),
                  {2,3,p[0],q[0],p[1],q[1],2**31-1}):
            ps,qs,a = witness(n,S)
            bound = verify(n,S,ps,qs,a)
            print(n,len(S),(prod(qs)-1)//prod(ps)-a,bound)
