"""Exact benchmark witnesses in factored-relative form; Python 3.10+."""
from fractions import Fraction as F
from math import isqrt, prod
from itertools import count, islice, combinations

T, R = 9968, F(101,100)
def prime(r):
    return r>=2 and all(r%i for i in range(2,isqrt(r)+1))

def small(S):
    free=(p for p in count(3,2) if p not in S and prime(p))
    return {**({2:4} if 2 not in S else {}),
            **dict.fromkeys(islice(free,7 if 2 not in S else 8),1)}

def base(E):
    return prod(p**a for p,a in E.items())

def gain(E):
    return sum((1-F(1,p**a))/p for p,a in E.items())

def constants():
    A=(3,5,7,11,13,17,19,23,29,31,37)
    for i in range(5):
        for S in combinations((2,)+A,i):
            E=small(S)
            assert base(E)<=52*10**9
            assert gain(E)>F(391 if 2 in S else 777,1000)
    loss=6*(1-R**-2+F(1,T)+R-1)+3*max(R**-2-R**-4,R**2-R)
    assert loss<F(237,1000)
    assert R**24<F(127,100) and 52*10**9*R**24<=F(7,1000)*10**13
    assert 10*8*1000<T**2 and T**4//10**13==987
    assert (F(8,35)-F(1,5))*987>=16
    print("loss bound",loss,"; constants OK")

def exchange(n,S):
    """Pre: n integer >= T^2, S set of <=4 primes.
    Returns B,P-list,Q-list,range of candidate t; filter as in survivors.
    Witness is (L/Q)*B*P*t for products P,Q of the lists.
    """
    assert n>=T*T and len(S)<=4
    E=small(S)
    B=base(E)
    def take(seq):
        return list(islice((p for p in seq if p not in S and prime(p)),6))
    ps=take(range(isqrt(n)+1,isqrt(int(n*R**4))+1))
    qs=take(range(n,int(n/R**2),-1))
    assert len(ps)==len(qs)==6
    Z=F(prod(qs),B*prod(ps))
    C=-(-Z//1)
    return B,ps,qs,range(C-n**2//10**13,C)

def survivors(ts,S):
    return (t for t in ts if all(t%s for s in S))

def test(n,S):
    B,ps,qs,ts=exchange(n,S)
    Z=F(prod(qs),B*prod(ps))
    assert not (set(ps+qs)&S) and all(B%s for s in S)
    assert len(set(ps+qs))==12 and all(n<p*p and p<=n for p in ps+qs)
    assert ts[-1]<Z and ts[0]/Z>1-F(7,1000*n)
    # exact normalized sigma change before extra factor t
    ratio=prod(F(q,q+1) for q in qs)
    for p,a in (small(S)|dict.fromkeys(ps,1)).items():
        power=p
        while power*p<=n:
            power*=p
        ratio*=1+(1-F(1,p**a))/(power*p-1)
    assert ratio*ts[0]/Z>1+F(14 if 2 in S else 53,100*n)
    cnt=sum(1 for t in survivors(ts,S))
    assert cnt*5>=len(ts)
    print(n,sorted(S),B,ps,qs,cnt,'of',len(ts))

if __name__=='__main__':
    constants()
    n=T*T
    _,ps,qs,_=exchange(n,set())
    for S in (set(),{3,5,7,11},{2,3,5,7},set(ps[:4]),set(qs[:4]),
              {2,ps[0],qs[0],2**31-1}):
        test(n,S)
    test(2**27,{3,5,7,11})
    test(10**8,{2,3,5,7})
