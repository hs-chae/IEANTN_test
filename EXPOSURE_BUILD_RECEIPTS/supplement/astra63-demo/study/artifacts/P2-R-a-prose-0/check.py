from fractions import Fraction as F
s=4096
t=s+1
def p(u,c):
    return u**5+u**4+2*u**3+6*u**2+24*u+c
count=0
for line in open("Proof.md"):
    if not line.startswith("|1"): continue
    L,U,B,Q=map(F,line.strip().strip("|").replace("−","-").split("|"))
    H=t**5*p(s,L-B)/s**6-p(t,U+B)**2/t**6
    J=10**9*H//1
    print(L,U,B,J)
    assert Q==J
    count+=1
assert count==10
