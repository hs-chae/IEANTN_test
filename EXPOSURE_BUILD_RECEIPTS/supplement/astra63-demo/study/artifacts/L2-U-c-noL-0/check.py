"""Exact tests, Python 3.10+, no packages."""
from fractions import Fraction as R
from math import isqrt, prod
from bisect import bisect_right

if not __debug__:
    raise SystemExit("Enable assertions")
T = 11562
N = T*T
b = R(101,100)
B = b**4
assert B < R(21,20) and B**47 < 11 and B*B < T
assert B**2+B/T < R(10,9)
assert R(N,77)-64 > R(N,80)
loss = 17*R(21,20)
assert 26-loss == R(815,100) and -27-26*loss > -500
assert (26-loss-8)*N > 500
# For x>=89693, log(x)>10 (e<3), nine iterations:
assert 3**10 < 89693 and R(1001,1000)**9 < b

def prime(t):
    return t >= 2 and all(t % d for d in range(2,isqrt(t)+1))

ps = [p for p in range(2,100001) if prime(p)]
def count(y):
    assert b*y <= ps[-1]
    return bisect_right(ps,b*y)-bisect_right(ps,y)
critical = sorted({T} | {p for p in ps if T <= p <= 89693})
worst = min((count(y),y) for y in critical)
print('critical points, minimum and first minimizer:',len(critical),worst)
assert worst[0] >= 9
print('at T-1:',count(T-1))

def take(start, step, k, S):
    result = []
    t = start
    while len(result)<k:
        assert t>=2
        if t not in S and prime(t):
            result.append(t)
        t += step
    return result

def test(n,S):
    assert n>=N and len(S)<=6 and all(prime(t) for t in S)
    U = take(isqrt(n)+1,1,30,S)
    V = take(n,-1,17,S)
    assert max(U)**2<=B**2*n and min(V)*B>n
    assert len(set(U+V)-S)==47
    P,Q = prod(U),prod(V)
    a = (Q-1)//P
    while a>0 and any(a%t==0 for t in S):
        a -= 1
    size = R(a*P,Q)
    assert 1-R(1,n)<=size<1
    Fgain = prod(1+R(1,p*p+p) for p in U)*prod(R(q,q+1) for q in V)
    c = n*(size*Fgain-1)
    assert c>8
    print('n, S, a, floor(certified c):',n,sorted(S),a,int(c))

for n in [N,N+1,1234567891]:
    test(n,{2,3,5,7,11,13})
    test(n,set(take(isqrt(n)+1,1,6,set())))
    test(n,set(take(n,-1,5,set())+[take(n+1,1,1,set())[0]]))
