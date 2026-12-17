from fractions import Fraction as Q
n=4096
m=n+1
v=Q(1,n)
r=Q(1,m)
p=lambda z:1+z+2*z**2+6*z**3+24*z**4
for B,k in zip([950,1087,1088,1360,1361],[301034,200651,199919,619,-114]):
    L=B-112
    U=B+129
    h=((1+v)*(p(v)-L*v**5)-(p(r)+U*r**5)**2)/r**4
    D=206+311*v+272*v**2+126*v**3+24*v**4
    C=72+132*r+288*r**2+576*r**3
    assert h==1+v*D-L*v*(1+v)**5-r*(C+U*(2*p(r)+U*r**5))
    j=10**6*(m**4*m*(n**5+n**4+2*n**3+6*n**2+24*n-L)*m**6-n**6*(m**5+m**4+2*m**3+6*m**2+24*m+U)**2)//(n**6*m**6)
    assert h*10**6//1==k==j
    print(B,k)

# Coefficients before dividing by r^4: shifted z^j gives
# r^j/(1-r)^(j+1); test the affine dependence through degree 6.
from math import comb
for d,c in [(0,0),(1,0),(0,1),(Q(1,3),Q(35,9))]:
    down=[1,1,2,6,24-d,120-c,720]
    up=[1,1,2,6,24+d,120+c,720]
    coeff=[sum(comb(i,j)*down[j]-up[j]*up[i-j] for j in range(i+1))
           for i in range(7)]
    print(d,c,coeff)
    assert coeff==[0]*4+[1-3*d,14-7*d-3*c,145-19*d-8*c]
