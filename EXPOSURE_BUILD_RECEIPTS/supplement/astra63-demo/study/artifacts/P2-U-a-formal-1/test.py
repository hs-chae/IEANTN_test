from fractions import Fraction as F

def H(q,w):
    return q**5+q**4+2*q**3+6*q**2+24*q+w

def test(s,B,c):
    a,b,L,U=112-B,129+B,24-c,24+c
    z,u=F(1,s-1),F(1,s)
    def P(v,w,r):
        return 1+r+2*r**2+6*r**3+v*r**4+w*r**5
    R=s**4*((1+z)*P(L,a,z)-P(U,b,u)**2)
    d=[206+a-5*c,311+5*a-10*c,272+10*a-10*c,126+10*a-5*c,24+5*a-c,a]
    h=[24+2*U+2*b,36+4*U+2*b,12*U+4*b,U**2+12*b,2*U*b,b**2]
    assert R==1-3*c+sum(d[i-1]*z**i-h[i-1]*u**i for i in range(1,7))
    if not c:
        n,m=s,s-1
        assert R==F(n**11*H(m,a)-m**6*H(n,b)**2,m**6*n**6)
    return R

for B in [950,1087,1088,1360,1361]:
    print(B,10**6*test(4097,B,0)//1)
for B in [0,318,950,1361,10**30]:
    for c in [0,F(1,3),1]:
        values=[test(t,B,c) for t in [4097,4098,5000,10**10]]
        assert all(x<y for x,y in zip(values,values[1:]))
