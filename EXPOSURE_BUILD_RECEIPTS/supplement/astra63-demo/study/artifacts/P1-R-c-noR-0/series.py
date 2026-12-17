"""Independent finite expansion from normalized prime approximations."""
from sympy import symbols, factorial, expand, series
b,c,z = symbols('b c z')
def P(w):
    return sum(factorial(i)*w**i for i in range(7))
def err(w):
    return b*w**4+c*w**5
v=z/(1-z)
N=(1+v)*(P(v)-err(v))-(P(z)+err(z))**2
W=expand(series(N,z,0,7).removeO()/z**4)
print(W.collect(z))
assert expand(W-(1-3*b+(14-3*c-7*b)*z+(145-8*c-19*b)*z**2))==0
print(W.subs({b:z**0/3,c:35*z**0/9}))
