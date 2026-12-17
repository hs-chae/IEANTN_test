from fractions import Fraction as Q
def P(z): return z**5+z**4+2*z**3+6*z**2+24*z
def H(t,d,c=0):
    q=t-1
    return Q(t**5*(P(q)-166-d-c*q),q**6)-Q((P(t)+406+d+c*t)**2,t**6)
for d,c,n in [(550,0,26618238),(624,0,20085623),(625,0,19997345),
              (851,0,46386),(852,0,-41892),(40,Q(1,5),11599115)]:
    h=H(3401,d,c)
    assert n < h*10**8 < n+1
    print(d,c,n)
