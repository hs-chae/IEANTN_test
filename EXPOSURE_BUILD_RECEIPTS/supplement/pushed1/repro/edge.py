"""Prove both signs using consecutive scaled rationals. log1p handles a displacement less than one."""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from boundary import *
def ball(x):
 n=floor(x)
 a,b=logx(n);u=(x-n)/n
 t=sum((-1)**(k+1)*u**k/k for k in range(1,7))
 return a+t,b+t+u**7/7
def prove():
 records=main()
 A=38358837682
 P=records['pi'][A];Q=records['pi'][records['edges'][A]['arg']]
 need(P==records['pi'][A+1] and records['edges'][A]['arg']==records['edges'][A+1]['arg'])
 e=sum(F(1,math.factorial(i))for i in range(40))
 E=e+F(2,math.factorial(40))
 def sign(h):
  lo,hi=ball(h)
  if E*h*Q<P*P*lo:return -1
  if e*h*Q>P*P*hi:return 1
  raise ValueError('undetermined')
 scale=10**20;l=A*scale;r=l+scale
 need(sign(F(l,scale))<0 and sign(F(r,scale))>0)
 while r-l>1:
  j=(r+l)//2
  if sign(F(j,scale))<0:l=j
  else:r=j
 need(sign(F(l,scale))<0 and sign(F(r,scale))>0)
 return dict(A=A,P=P,Q=Q,scale=scale,lower=l,upper=r)
if __name__=='__main__':print(json.dumps(prove(),sort_keys=True))
