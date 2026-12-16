"""Independent rational strict obstruction in a unit interval and value at its right endpoint."""
from fractions import Fraction as F
from math import factorial
from subprocess import check_output
import sys,json
def need(ok,why):
 if not ok:raise ValueError(why)
def twice_atanh(z):
 need(0<=z<=F(1,3),'atanh')
 v=sum(2*z**i/i for i in range(1,90,2))
 return v,v+2*z**91/(91*(1-z*z))
def log(x):
 k=(x.numerator//x.denominator).bit_length()-1
 a,b=twice_atanh(F(1,3))
 c,d=twice_atanh((x-2**k)/(x+2**k))
 return k*a+c,k*b+d
def show(x,n=30):
 y=x.numerator*10**n//x.denominator
 sign='-' if y<0 else ''
 y=abs(y)
 return f"{sign}{y//10**n}.{y%10**n:0{n}}"
e=sum(F(1,factorial(i))for i in range(62));E=e+F(2,factorial(62))
x0=38358837682
j=int(x0/E)
need(j==int((x0+1)/e),'shifted step')
args=[x0,x0+1,j]; counts=[]
lines=check_output([sys.argv[1],*map(str,args)],text=True).splitlines()
for x,row in zip(args,lines,strict=True):
 n,q=map(int,row.split());need(n==x,'input');counts.append(q)
a,b,m=counts
need((a,b,m)==(1644673232,1644673232,632207037),'counts')
def val(x):
 L,H=log(x)
 return e*x*m-H*a*a,E*x*m-L*a*a
need(e*m*x0>a*a,'derivative')
scale=10**24
r,s=x0*scale,(x0+1)*scale
while r+1<s:
 k=(r+s)//2;lo,hi=val(F(k,scale))
 if lo>0:s=k
 elif hi<0:r=k
 else:raise ArithmeticError('separation')
need(val(F(r,scale))[1]<0<val(F(s,scale))[0],'root enclosure')
x=F(x0+1)
l,h=log(x);u,v=val(x)
Ylo,Yhi=l**5*u/x**2,h**5*v/x**2
need(F('0.00000752963')<Ylo<Yhi<F('0.00000752964'),'value')
print(json.dumps(dict(sieve=lines,strict_root=[show(F(k,scale),24)for k in (r,s)],Y_at_right_endpoint=[show(Ylo),show(Yhi+F(1,10**30))]),sort_keys=True))
