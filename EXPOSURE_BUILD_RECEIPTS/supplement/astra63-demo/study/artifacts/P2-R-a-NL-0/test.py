from fractions import Fraction as F
def bound(p,b,T):
    D=[p-206,5*p-311,10*p-272,10*p-126,5*p-24,p]
    E=[72+2*b,132+2*b,288+4*b,576+12*b,48*b,b*b]
    val=1-sum(F(d,(T-1)**i)+F(e,T**i) for i,(d,e) in enumerate(zip(D,E),1))
    def H(q,z):
        return sum(F(j,z**i) for i,j in enumerate([1,1,2,6,24,q],1))
    assert val==T**5*H(-p,T-1)-T**6*H(b,T)**2
    return val
for r,k in [(950,30),(1080,20),(1350,0)]:
    val=bound(r-112,r+129,4097)
    print(r,val,float(val))
    assert val>F(k,100)
assert 1-F(981-206,4096)-F(72+2444,4097)<F(1,5)
print('reverse',float(bound(981,1222,4097)))
