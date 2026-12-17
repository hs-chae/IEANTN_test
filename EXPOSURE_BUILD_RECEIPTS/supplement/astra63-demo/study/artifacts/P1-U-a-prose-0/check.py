from fractions import Fraction as F
def endpoint(A,b,c):
    a=F(1,A+1)
    Q=F(A+1,A)
    P=lambda u: 1+u+2*u**2+6*u**3+24*u**4
    R=65*Q+49*Q**2+38*Q**3+30*Q**4+24*Q**5
    H=72+132*a+288*a**2+576*a**3+2*c*P(a)+c*c*a**5
    D=H+b*Q**6-R
    Y=(Q*(P(a*Q)-b*(a*Q)**5)-(P(a)+c*a**5)**2)/a**4
    assert Y==1-a*D
    return D,H,Y
for B,l,h in [(550,2495,2496),(624,2717,2719),(625,F(13604,5),2722)]:
    D,H,Y=endpoint(3400,166+B,406+B)
    print(B,D,float(D),float(H),float(Y))
    assert l<D<h
    if B==550: assert H<1985
