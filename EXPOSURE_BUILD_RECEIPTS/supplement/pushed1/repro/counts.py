"""Exact ordering for large specialized witness counts. Ambiguous comparisons are rejected."""
from functools import lru_cache,total_ordering
from fractions import Fraction as F
import math,re
def need(b):
 if not b:raise ArithmeticError('count')
def expbox(v):
 # .69314 < log(2) < .69315. Prove by 10 terms of the atanh series.
 t=sum(F(2,k*3**k)for k in range(1,20,2))
 need(F('.69314')<t and t+F(9,4*21*3**21)<F('.69315'))
 return (1<<int(F(v)/F('.69315'))),(1<<(1+int(F(v)/F('.69314'))))
def integers(s):
 if s=='central':return (1<<(2*(5790593-23))),1<<(2*5790593)
 if s=='exp30000':return expbox(30000)
 if s=='exp110000+1':
  a,b=expbox(110000)
  return a+1,b+1
 if s=='mixed':
  r=math.comb(253338447,16286)
  a,b=expbox(23000)
  return r*a,r*b
 m=re.fullmatch(r'choose\(([1-9][0-9]*),([1-9][0-9]*)\)(?:\*([1-9][0-9]*)|/([1-9][0-9]*))?',s)
 if m:
  a,b,r,d=[int(y or 1)for y in m.groups()]
  need(b<=min(a,50000) and a<=10**16)
  v=(math.comb(a,b)*r+d-1)//d
 else:
  need(s=='' or re.fullmatch('[1-9][0-9]*',s))
  v=int(s or 0)
 return v,v
@total_ordering
class Count:
 def __init__(self,s):
  self.s=s;self.lo,self.hi=integers(s)
 def __bool__(self):return self.hi>0
 def __eq__(self,t):
  if t is None:return False
  return self.s==t.s or self.lo==self.hi==t.lo==t.hi
 def __lt__(self,t):
  if self==t:return False
  need(self.hi<t.lo or t.hi<self.lo)
  return self.hi<t.lo
@lru_cache(None)
def countval(s):return Count(s)
def latex(v):
 if v=='central':return r'\binom{5790593}{2895296}^2'
 if v=='exp30000':return r'\lfloor e^{30000}\rfloor'
 if v=='exp110000+1':return r'\lfloor e^{110000}\rfloor+1'
 if v=='mixed':return r'\binom{253338447}{16286}\lfloor e^{23000}\rfloor'
 a,b,r,d=re.fullmatch(r'choose\(([1-9][0-9]*),([1-9][0-9]*)\)(?:\*([1-9][0-9]*)|/([1-9][0-9]*))?',v).groups()
 x=r'\binom{'+a+'}{'+b+'}'
 if r:x=r+r'\cdot '+x
 if d:x=r'\lceil '+x+'/'+d+r'\rceil'
 return x
