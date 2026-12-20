"""Odd sieve. For each i, ceil of relative width before taking max. No floats."""
import numpy as np, math,sys
def main():
 n=2**29+2**20
 odd=np.ones(n//2,dtype=np.bool_);odd[0]=False
 for k in range(3,math.isqrt(n)+1,2):
  if odd[k//2]:odd[k*k//2::k]=False
 p=2*np.flatnonzero(odd)+1
 print('j,r,ppm,worst_left,prime_right')
 for j in range(7,29):
  a=1<<j
  start,stop=np.searchsorted(p,[a,2*a])
  x=p[start-1:stop].copy();x[0]=a
  if not (p[start-1]<a<p[start] and p[stop-1]<2*a<p[stop]):raise ValueError('cover')
  for r in (1,2,3,4,6,8,12,16,24,32,48,64,128,256,512,1024,2048,4096,8192,16384):
   y=p[start-1+r:stop+r]
   m=int((1+((y-x)*1000000-1)//x).max())
   b=np.flatnonzero((y-x)*1000000>(m-1)*x)
   from fractions import Fraction
   i=max(b,key=lambda i:Fraction(int(y[i]),int(x[i])))
   if not ((y*1000000<=x*(m+1000000)).all() and y[i]*1000000>x[i]*(m+999999)):raise ValueError('endpoint')
   print(j,r,m,x[i],y[i],sep=',')
if __name__=='__main__':main()
