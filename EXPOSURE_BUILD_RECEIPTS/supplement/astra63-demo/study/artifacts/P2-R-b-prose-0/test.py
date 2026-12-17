"""Run under ordinary Python 3 without -O; only integer/rational arithmetic."""
from fractions import Fraction as Q

def H(a,t): return t**5+t**4+2*t**3+6*t**2+24*t+a

def direct(n,m,M,c,d):
    k=n+1
    return Q(k**11*H(m-c*n,n)-n**6*H(M+d*k,k)**2,(n*k)**6)

def expanded(n,m,M,c,d):
    u,z=Q(1,n),Q(1,n+1)
    F=sum(a*u**j for j,a in enumerate(
        [206+m,311+5*m,272+10*m,126+10*m,24+5*m,m],1))
    G=sum(a*z**j for j,a in enumerate(
        [72+2*M,132+2*M,288+4*M,576+12*M,48*M,M*M],1))
    return (1+F-G-c*(1+u)**5
            -2*d*(1+z+2*z**2+6*z**3+24*z**4+M*z**5)-d*d*z**4)

for r,expected in [(950,301034597),(1087,200651947),(1088,199919227),
                   (1360,619367),(1361,-113353)]:
    val=direct(4096,112-r,129+r,0,0)
    assert val==expanded(4096,112-r,129+r,0,0)
    assert val*10**9//1==expected
    print(r,expected)

for n in (1,10,4096,10**6):
    for args in [(-206,0,0,0),(-900,129,Q(1,3),Q(2,7))]:
        assert direct(n,*args)==expanded(n,*args)<direct(n+1,*args)
print("checks passed")
