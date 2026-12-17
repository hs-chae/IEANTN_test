from fractions import Fraction as F
# Evaluate original normalized difference at the two hypothetical bracket corners.
# U(exp(s),c)/exp(s):
def u(s,c):
    r = F(0)
    for k in (c,24,6,2,1,1):
        r = (r+k)/s
    return r
def corner(t,B,current,previous):
    return t**6*(u(t-1,previous-B)/t-u(t,current+B)**2)
for B in [950,1086,1359,1378]:
    L,R = [corner(4097,B,i,j) for i,j in [(129,112),(112,129)]]
    assert L<R
    if B<=1359:
        assert L>1-F(18+3*B,4097)>0
    else:
        assert R<0
    print(B, L*10**6//1, R*10**6//1)
