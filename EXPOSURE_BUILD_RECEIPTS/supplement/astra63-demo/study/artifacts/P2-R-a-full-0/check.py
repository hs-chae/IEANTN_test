"""Run with /usr/bin/python3 (assertions enabled). Exact rational arithmetic."""
from fractions import Fraction as F
from math import comb, factorial

def lift(p,h):
    # ascending coefficients of (1+v)^h p(v/(1+v))
    return [sum(a*comb(h-i,j-i) for i,a in enumerate(p) if i<=j)
            for j in range(h+1)]

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def diff(p,q):
    h=len(p)-1
    assert len(q)==h+1
    r=lift(q,h)
    d=mul(p,lift([1],2*h+1))
    for i,a in enumerate(mul(r,r)):
        d[i]-=a
    return d

def val(p,x):
    return sum(a*x**i for i,a in enumerate(p))

def P(c):
    return [1,1,2,6,24,c]

assert diff(P(0),P(0))==[0]*4+[1,140,1070,3712,7606,11272,12308,9032,4313,1388,270,24,0]
assert all(x<0 for x in diff(P(-700),P(0))[5:])
assert lift(P(0),5)==[1,6,16,28,51,34]

def test(a,b,d,expected,reverse=False,n=4096):
    if reverse: a,b=b,a
    L,U=a-d,b+d
    if not reverse:
        assert L<=-700 and U>=0
        assert all(x<0 for x in diff(P(L),P(U))[5:])
    v=F(1,n)
    y=val(diff(P(L),P(U)),v)/v**4/(1+v)**6
    def R(c,k):
        return sum(x*k**(5-i) for i,x in enumerate(P(c)))
    assert y==F((n+1)**5*R(L,n),n**6)-F(R(U,n+1)**2,(n+1)**6)
    floor=y*10**6//1
    print(a,b,d,floor)
    assert floor==expected and y*10**6>floor

for d,m,r in [(950,301034,False),(1087,200651,False),(1360,619,False),
              (1105,199919,True),(1378,-114,True)]:
    test(112,129,d,m,r)
for d,l,u in [(950,307286,307433),(1096,200309,200456),(1097,199577,199723),
              (1369,277,423),(1370,-456,-309)]:
    test(120,F(601,5),d,l)
    test(120,F(601,5),d,u,True)

assert sum(F(339,100)**k/factorial(k) for k in range(11))>29
assert 80**15 < 29**20
assert 724*(2048-7)>720*2048
assert F(4097,4096)**6<F(428,9*47)
def grow(c,a,b):
    return diff([1,1,2,6,F(71,3),120-c,a],[1,1,2,6,F(73,3),120+c,b])
for a,b in [(700,740),(740,700)]:
    for c in [0,1,2,F(35,9)]: # degree <= 2 in c
        assert grow(c,a,b)[:6]==[0]*5+[F(35,3)-3*c]
D=grow(F(35,9),700,740)
assert D[6]==F(428,9)
assert [x//1 for x in D[7:]]==[6444,54630,217115,517986,773819,629055,
            1369442,991183,535633,209570,56133,9216,700]
print("critical:",*[str(x) for x in D])
print("OK")
assert 8*sum(F(339,100)**k/factorial(k) for k in range(11))**16>F(92211,10000)*2**78
