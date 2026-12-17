from fractions import Fraction as F
def B(u,x): return 1+x+2*x**2+6*x**3+24*x**4+u*x**5
def Y(d,reverse=False,t=4097):
    r=F(1,t); z=1/(1-r)
    a,b=(129,112) if reverse else (112,129)
    l,u=a-d,b+d
    y=(z*B(l,r*z)-B(u,r)**2)/r**4
    T=72+2*u+(132+2*u)*r+(288+4*u)*r**2+(576+12*u)*r**3+48*u*r**4+u**2*r**5
    P=65*z**2+114*z**3+152*z**4+182*z**5+206*z**6
    assert y==1-r*(T+(-206-l)*z**6+r*P)
    return y
for rev in [False, True]:
    for target in [F(1,5),0]:
        d=next(k for k in range(950,1500) if Y(k,rev)<target)
        for k in [950,d-1,d]:
            print(rev,k,Y(k,rev)*10**7//1)
for d,result in [(950,3010345),(1087,2006519),(1088,1999192),(1360,6193),(1361,-1134)]:
    def C(c,k): return k**5+k**4+2*k**3+6*k**2+24*k+c
    n,m=4097,4096
    assert 10**7*(n**11*C(112-d,m)-m**6*C(129+d,n)**2)//(m**6*n**6)==result==Y(d)*10**7//1
    for t in [4098,5000,10**10]:
        assert Y(d)<Y(d,t=t)<1
