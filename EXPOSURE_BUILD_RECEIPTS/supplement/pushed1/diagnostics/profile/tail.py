"""Exact scalar inequalities in the analytic continuation of the 46-rank profile."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import csv
def need(x):
 if not x:raise ValueError('inequality')
B=2**20
a=F(1117,1000);b=F(1006,1000)
t=F(100031,100000)
rows=list(csv.DictReader((Path(__file__).resolve().parents[2]/'design/input/windows.csv').open()))
for j in range(10,28):
 x,=[int(v['ppm'])for v in rows if int(v['j'])==j and v['r']=='16']
 need(1+F(x,10**6)<=(b if j>=19 else a))
need(F(B,b)>2**19 and F(2719,1000)**19<2**28)
need(t-1>(1+t)*F(1,20)/19**2 and t**16<b<a)
need(1024>a*b)
need(16/(a*a+a/1024+F(1,B))-11*b>F(174,100))
need(a**16*b**11<F(63,10))
need(F(174,100)-F(63,100)-F(174*63,10000*B)>F(11,10))
need(comb(16,11)==4368)
need(4368*(F(1,10)-F(1,B**2)-11*(b/(10*B)+F(1,B**2)))>430)
need(430*B**2>=100)
print('All analytic tail scalars passed. Assumes the theta table in Dusart 2018, Theorem 4.2.')
