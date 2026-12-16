"""Exact rational audit of the error estimate for directed.h. No floating-point arithmetic."""
from fractions import Fraction as F
M,Q=2**55,2**42
def check(cond):
 if not cond:raise ArithmeticError('error allowance')
check(F(4,9)+2+F(1,3)+1<4)
tail=2*M*F(1,3)**43/43/(1-F(1,9))
check(tail<1)
allowance=1+2*sum(1+F(4,j)for j in range(1,42,2))
check(allowance==F(431497283815500547,6845630929362225)<70)
check(46*70<M//Q==8192)
check(1+46*allowance*Q/M<2)
check(46*211==9706>8192)
for n,lo,hi in [(2,F(693,1000),F(694,1000)),(3,F(1098,1000),F(1099,1000))]:
 z=F(n-1,n+1)
 v=2*sum(z**j/j for j in range(1,42,2))
 check(lo<v and v+2*z**43/43/(1-z*z)<hi)
print('Upper bound in fine units per series:',allowance)
print('Total error in coarser units is strictly below two.')
