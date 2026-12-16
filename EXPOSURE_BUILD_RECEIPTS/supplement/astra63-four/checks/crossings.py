"""Pin the actual rightmost point or jump for each tested level on the verified interval."""
from fractions import Fraction as F
from math import factorial
from subprocess import check_output
from functools import cache
import sys,json
def need(b):
 if not b:raise ArithmeticError('insufficient separation')
def bounds(z):
 need(0<=z<=F(1,3))
 s=sum(2*z**i/i for i in range(1,94,2))
 return s,s+2*z**95/(95*(1-z*z))
@cache
def log(x):
 k=(x.numerator//x.denominator).bit_length()-1
 a,b=bounds(F(1,3))
 c,d=bounds((x-2**k)/(x+2**k))
 return k*a+c,k*b+d
def show(x,n=24):
 y=x.numerator*10**n//x.denominator
 sign='-' if y<0 else ''
 y=abs(y)
 return f"{sign}{y//10**n}.{y%10**n:0{n}}"
e=sum(F(1,factorial(i))for i in range(62)); E=e+F(2,factorial(62))
D=1<<56
need(195872848475778346<=e*D<E*D<195872848475778347)
need(49946518145322873<=log(F(2))[0]*D<log(F(2))[1]*D<49946518145322874)
need(E**24<38358837682 and e**27>331318235740)
@cache
def pi(n):
 x,p=map(int,check_output([sys.argv[1],str(n)],text=True).split())
 need(x==n)
 return p
def check(c,n,p,q):
 h=F(c,10**12) if c!=666666666667 else F(2,3)
 j=int(n/E);k=int((n+1)/E)
 need(38358837682<=n<=331318235739 and j==int(n/e) and k==int((n+1)/e))
 need(pi(n)==p and pi(j)==q)
 b=pi(k)
 need(0<=b-q<=1 and E*b*(n+1)<40*p*p)
 # Between jumps Y' has the sign of p^2 t (2t-6) - e q x (t-5) > 0 here.
 def value(x,y,m):
  l=log(x)[0];u=log(y)[1]
  return e*m*l**5/y-p*p*u**6/x**2,E*m*u**5/x-p*p*l**6/y**2
 def ev(x,m):
  return value(F(x),F(x),m)
 def showval(v):
  return [show(v[0]),show(v[1]+F(1,10**24))]
 v=ev(n,q)
 need(v[1]<h and ev(n+1,b)[0]>h)
 result=dict(c=str(h),a=n,pi=p,j=j,q=q,k=k,b=b,Y_at_a=showval(v))
 a=n;z=n+1;m=q
 if b!=q:
  need(k==j+1 and n<e*k<E*k<n+1)
  left=value(e*k,E*k,q);right=value(e*k,E*k,b)
  result.update(left=showval(left),right=showval(right))
  if left[1]<h<right[0]:
   result.update(endpoint='closed jump',prime=k,
                 x=[show(e*k),show(E*k+F(1,10**24))])
   return result
  if left[0]>h:z=e*k
  elif right[1]<h:a=E*k;m=b
  else:raise ArithmeticError('jump')
 scale=10**24
 a=int(a*scale)+1;z=int(z*scale)-1
 need(ev(F(a,scale),m)[1]<h<ev(F(z,scale),m)[0])
 while z-a>1:
  d=(a+z)//2
  l,u=ev(F(d,scale),m)
  if u<h:a=d
  elif l>h:z=d
  else:raise ArithmeticError('precision')
 result.update(endpoint='open root',m=m,x=[show(F(x,scale)) for x in (a,z)])
 return result
data=[]
for line in open(sys.argv[2]):
 if line.startswith('candidate'):
  c,n,p,q,v=map(int,line.split()[1:])
  data.append(check(c,n,p,q))
need(len(data)==13)
print(json.dumps(data,indent=1))

