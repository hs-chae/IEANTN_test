"""Compressed rational order for the explicitly fixed F4(2000) terms. Never equate an interval to the value."""
from pathlib import Path
import sys,functools
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from extremes import block
@functools.lru_cache(None)
def bracket(u):
 # Exact prime-list specification and exact comparison enclosures of the two F4 rationals.
 s=22;d=s**3;m=d+u
 q={4:4959919,11:6036923}[u];r={4:96,11:352}[u]
 a,z,n,c,h,lo,hi=block(d*q,m,d,1070)
 need(n==c==r and z==q and 2**22<a<q<2**23,'F4 slice')
 gap=F(2*24*r*m*9,8*u*q*4001*3**4001)
 need(gap<F('1e-1900'),'series remainder')
 return lo*F(m,u*q)-gap,hi*F(m,u*q)
@functools.total_ordering
class Symbol:
 def __init__(self,u):
  self.u=u
  self.lo,self.hi=bracket(u)
 def __str__(self):return 'F4(2000,'+str(self.u)+')'
 def __eq__(self,x):
  if isinstance(x,Symbol):return x.u==self.u
  if isinstance(x,F):need(x<self.lo or x>self.hi,'ambiguous comparison')
  return False
 def __lt__(self,x):
  if self==x:return False
  l,h=(x.lo,x.hi)if isinstance(x,Symbol)else (x,x)
  need(h<self.lo or l>self.hi,'overlapping')
  return self.hi<l
