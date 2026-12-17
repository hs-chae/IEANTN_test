from fractions import Fraction as Q
def B(t):
    return t**5+t**4+2*t**3+6*t**2+24*t
def Y(t,l,u):
    w=t-1
    return (t**6*(B(w)+l)/w**6-(B(t)+u)**2/t**5)/t
t=Q(4097)
for H in (950,1084,1110):
    v=Y(t,112-H,129+H)
    z=Y(t,129-H,112+H)
    assert 1-(23+3*H)/t < v < z < 1+(50-3*H)/t
    print(H,int(v*10**6),int(z*10**6))
