"""Run with /usr/bin/python3 test.py (no -O)."""
from fractions import Fraction as F
from math import prod, isqrt, gcd

def primes(lo,hi):
    # inclusive; lo >= 2
    flags=bytearray([1])*(hi-lo+1)
    for i in range(2,isqrt(hi)+1):
        first=max(i*i, ((lo+i-1)//i)*i)
        if first<=hi:
            flags[first-lo::i]=bytes((hi-first)//i+1)
    return [lo+j for j,f in enumerate(flags) if f]

def check(r,a,b,K,d,s):
    assert r**a<=F('1.16') and r**b*93<=100
    assert s<=3*d and d>=6 and min(a*K-12*d,b*K-7*d)>=s
    print('transfer',r,a,b,K,d,s)

check(F('1.01'),14,7,9,6,18)
check(F('1.005'),29,14,5,7,21)
assert F('.93')**7*16>F('1.16')**12
assert F('8.9')*F('1.16')*F('1.1601')<12 and F('7.6')*93>700
assert F(10000,128)**6>=40*10**8
for h,bound in [(F('.16'),F('.12')),(F(7,93),F('.04'))]:
    assert h-(1+h)*h/8-F(112,7888)>bound

def sample(n,d):
    x=isqrt(n)
    ps=primes(x+1,x+3000)
    qs=primes(n-10000,n)[::-1]
    P=prod(ps[:12*d]); Q=prod(qs[:7*d])
    top=Q//P
    # protect a prime dividing the naive floor if possible
    f=next((i for i in range(2,10001) if top%i==0),None)
    S=set(primes(2,200)[:3*d-4]+[ps[12*d],qs[7*d],2147483647])
    if f: S.add(f)
    assert len(S)<=3*d and gcd(prod(S),P*Q)==1
    assert ps[12*d-1]**2*10000<=116**2*n and qs[7*d-1]*100>93*n
    u=top
    while gcd(u,prod(S))>1: u-=1
    assert (20*n-1)*Q<20*n*u*P<20*n*Q
    gain=F(u*P,Q)
    for p in ps[:12*d]:
        gain*=1+F(1,p*(p+1))
    for q in qs[:7*d]:
        gain*=F(q,q+1)
    c=(gain-1)*n
    assert c>d
    print(n,d,'floor decrement',top-u,'floor certified c',int(c))
for n in (11562**2,11562**2+1,20000**2-1):
    for d in (6,9):
        sample(n,d)
