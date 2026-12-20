"""Separate square-start Eratosthenes, logarithms from Decimal bins plus a rational correction."""
import numpy as np
from decimal import Decimal as D,getcontext
getcontext().prec=50
Q=1<<32; B=1<<16; M=1<<26
# log(a/B) known to less than one Q-unit after nearest rounding to 50 digits and floor
table=np.array([int((D(a)/B).ln()*Q) for a in range(B,2*B+1)],dtype='int64')
isprime=np.ones(M,dtype=bool); isprime[:2]=False
for p in range(2,8192):
 if isprime[p]:isprime[p*p::p]=False
indices=np.flatnonzero(isprime); powers=[indices]; weights=[indices]
for n in range(2,26):
 v=indices[indices<=8192]
 # stop before exponentiation can overflow
 u=[int(p) for p in v if int(p)**n<M]
 powers.append(np.array([p**n for p in u],dtype='int64'));weights.append(np.array(u,dtype='int64'))
m=np.concatenate(powers); order=m.argsort();m=m[order];p=np.concatenate(weights)[order]
k=np.searchsorted(1<<np.arange(27),p,side='right')-1
a=(p*B)>>k
b=a<<k
# z=(p*B-b)/b < 1/B. 0 <= z-log(1+z) <= z²/2. Products < 2^59.
lo=k*(table[B]-1)+table[a-B]-1+((p*B-b)*Q)//b-1
s=np.cumsum(lo)
if m[-1]>=M or (np.diff(m)<=0).any() or len(m)>5000000:raise ValueError('enumeration')
for j in range(20,26):
 i,l=m.searchsorted([1<<j,1<<(j+1)])
 left=np.maximum(1<<j,m[i-1:l])
 right=np.append(m[i:l],1<<(j+1))
 total=s[i-1:l]
 # all residuals bounded by 96 Q-units per jump
 z=max((right*Q-total).max(),(total+96*np.arange(i,l+1)-left*Q).max())
 print(j,(int(z)+Q-1)//Q)
