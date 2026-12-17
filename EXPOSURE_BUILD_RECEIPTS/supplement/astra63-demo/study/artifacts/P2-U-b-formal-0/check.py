from math import comb
from fractions import Fraction as F
def coeff(k,a,b,d=0):
    p=[1,1,2,6,24-d,a]
    q=[sum(p[j]*comb(5-j,i-j) for j in range(i+1)) for i in range(6)]
    q[4]=51+d
    q[5]=34+b
    return sum(p[i]*comb(11,k-i) for i in range(min(5,k)+1))-sum(
        q[i]*q[k-i] for i in range(6) if 0<=k-i<=5)
print([coeff(k,0,0) for k in range(17)])
print([int(81*coeff(k,F(1051,9),F(1121,9),F(1,3))) for k in range(17)])
def P(r,a):
    return r**5+r**4+2*r**3+6*r**2+24*r+a
r=4096
t=r+1
B=(r*t)**6
for D,m in [(950,30103),(1087,20065),(1088,19991),(1360,61),(1361,-12)]:
    n=t**11*P(r,112-D)-r**6*P(t,129+D)**2
    assert 0<10**5*n-m*B<B
    print(D,m)
assert F(7478,9)>800*F(t,r)**6
terms=[]
for k in range(5,17):
    c=-coeff(k,-100,100)
    assert c>0
    l=coeff(k,-100,100)-coeff(k,-100,101)-int(k==10)
    s=f'{c} + {comb(11,k-5)}*u'
    if l: s+=f' + {l}*v'
    if k==10: s+=' + v^2'
    terms.append(f'({s})*z^{k-4}')
open('Loss.lean','w').write('import Mathlib\nset_option maxHeartbeats 4000000\nnoncomputable section\n\ndef loss (u v z : ℝ) :=\n  '+' +\n  '.join(terms)+'\n')
