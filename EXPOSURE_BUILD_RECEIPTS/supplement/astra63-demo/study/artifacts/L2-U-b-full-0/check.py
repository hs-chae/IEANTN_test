"""Exact transfer checks and constructive tests. Run with Python 3 (no -O)."""
from fractions import Fraction as Q
from math import prod, isqrt

if not __debug__:
    raise RuntimeError("assertions required")


def verify(T, r, K, delta, t, a, b, j, c, u):
    assert T >= 1 and r > 1 and K >= 1 and delta > 0
    assert min(a,b) >= 1 and min(j,t) >= 0
    assert r**(2*t+a+b) <= T
    h = K*t
    D = K*(2*a-b)
    H = K*(a*(t+a)+b*(t+b))
    B = K*sum(r**i for i in range(t+1,t+a+1))
    G = K*sum(1/(r**i*(r**i+Q(1,T))) for i in range(t+1,t+b+1))
    F = B+delta
    assert F < T*T
    C = G-F-G*F/T**2
    U = Q(3,2)**(K*b)/2**(K*a)
    assert C > c > 0 and U > u
    assert D >= 2+2*j
    assert delta*T**(D-2) >= (h+1)*r**H*(T**(2*j)+2**h)
    print("T,r,K,h,j =",T,r,K,h,j,"floors of 1000*(G,B,C,U):",
          [1000*z//1 for z in (G,B,C,U)])
    return h,D,H,G,B


T,r,K,delta = 11562,Q(101,100),9,Q(1,2)
assert r**43 < 2
rows = [(1,13,23,8,33,16),(12,7,12,5,Q(1,2),Q(11,10))]
for row in rows:
    t,a,b,j,c,u = row
    h,D,H,G,B = verify(T,r,K,delta,*row)
    if t == 1:
        assert (D,H) == (27,6606)
        assert 16119 < G*100 < 16200 and 12600 < B*100 < 12679
        cap = 4*10**28
    else:
        assert (D,H) == (18,3789)
        assert 7490 < G*100 < 7500 and 7300 < B*100 < 7389
        cap = 3*10**16
    assert r**H < cap
    assert 1000*G*(B+delta) < T*T and B+delta < 128
    assert 2**h < T**(2*j) and T**(D-2-2*j) > 4*(h+1)*cap

# A weakened occupancy input implied by the given one.
verify(12000,Q(1011,1000),8,Q(1,2),1,13,23,6,20,10)


def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))


def sample(L,R):
    ps = []
    for p in range(L//1+1,R//1+1):
        if prime(p):
            ps.append(p)
            if len(ps) == K:
                return ps
    raise ValueError("short band")


def ceil(v):
    return -((-v)//1)


def test(row):
    t,a,b,j,c,u = row
    x,n = T,T*T
    big = sum((sample(n/r**i,n/r**(i-1)) for i in range(1,t+a+1)),[])
    small = sum((sample(x*r**(i-1),x*r**i) for i in range(1,t+b+1)),[])
    assert len(set(big+small)) == K*(2*t+a+b)
    h = K*t
    for case,S in enumerate([set(big[:h]),set(small[:h]),
                             {2,3,5,7,11,13,17,19,2**31-1}]):
        assert len(S)<=h and all(map(prime,S))
        P = [p for p in big if p not in S][:K*a]
        W = [p for p in small if p not in S][:K*b]
        assert len(P)==K*a and len(W)==K*b
        assert all(x<p<=n for p in P+W)
        R = Q(prod(P),prod(W))
        z = ceil(R)-1
        while any(z%s==0 for s in S):
            z -= 1
        assert 0 < (1-delta/n)*R <= z < R
        lower = z/R*prod(Q(p,p+1) for p in P)*prod(
                1+Q(1,q*(q+1)) for q in W)
        assert n*(lower-1)>c
        assert Q(3,2)**len(W)/2**len(P)>u
        print("h,case =",h,case,"floor of certified scaled excess =",
              (n*(lower-1))//1,"z =",z)


for row in rows:
    test(row)
