from fractions import Fraction as Q
from math import ceil

def P(t, c):
    t = Q(t)
    return 1 + 1/t + 2/t**2 + 6/t**3 + 24/t**4 + c/t**5

def gap(t, a, b):
    return t**4*(Q(t,t-1)*P(t-1,a) - P(t,b)**2)

def F(r):
    return gap(3401, -166-r, 406+r)

assert Q('0.26618238') < F(550) < Q('0.26618239')
assert F(Q('624.96992')) > Q(1,5) > F(Q('624.96993'))
assert F(Q('851.52545')) > 0 > F(Q('851.52546'))
print('endpoint tests OK')

for q, R, expected in [(Q(1,5),1010,[281,136,64,28,10,2,-2]),
                        (0,1237,[281,135,63,27,10,2,-2])]:
    D = [572]
    for t in range(3401,3408):
        M = t*(gap(t,-166-R,R-166)-q)
        D.append(ceil((M + Q(t,t-1)**6*D[-1])/2))
    print(q,R,D)
    assert D[1:] == expected and D[-1] < 0
