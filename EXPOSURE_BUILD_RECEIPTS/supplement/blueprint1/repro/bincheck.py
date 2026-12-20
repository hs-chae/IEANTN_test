"""Independent log enclosures. Reproduce the submitted margins on all starts."""
from fractions import Fraction as F
def logbox(z):
 i=z.bit_length()-1
 def log(y):
  u=(y-1)/(y+1)
  a=sum(2*u**j/j for j in range(1,45,2))
  return a,a+2*u**45/(45*(1-u*u))
 a,b=log(F(2));c,d=log(F(z,2**i))
 return a*i+c,b*i+d
def bins():
 for e in range(29,44):
  for j in range(1 if e==43 else 16):
   l=(16+j)*2**(e-4);r=l+2**(e-4)
   a,b=logbox(l)
   width=2**(e-23)
   n=int(l/(width*b**4));c=1+int(r/(2*a**5))
   if not (n*width*b**4<=l<(n+1)*width*a**4 and 2*(c-1)*b**5<r<=2*c*a**5):raise ArithmeticError
   yield n,c
if __name__=='__main__':
 for n,c in bins():print(n,c)
