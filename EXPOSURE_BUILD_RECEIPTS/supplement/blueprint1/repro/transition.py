"""Recheck finite arithmetic in the unscored transition argument, including older region."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from transfer import *
from pathlib import Path
from math import comb,factorial
def check():
 out={}
 def test(s,q,v):
  if not q.h<F(v):raise ValueError((s,float(q.h)))
  out[s]=[str(float(q.h)),str(v)]
 def B(x):return Box(F(str(x)))
 H=3*10**12;L=log(H)
 test('left end',B(28.72963)-L,0)
 test('older cutoff',B('.179')*F('5.5666305'),1)
 test('alternate cutoff',B('.204')*F('4.896'),1)
 test('count allowance',B('17.4194')+6/L,18)
 test('exponential slope',B(8)/3+2*log(L)/L,3)
 test('height truncation',(1+exp(-110)*7)/(1-exp(-10)),'1.00005')
 test('remote zeros',2*exp(1+F(1,10**40))*131*3**6*exp(-120)/(1-2*exp(-6)),'1e-42')
 test('discarded',20000**4*(B('1e-42')+10*exp(-110)+50001*exp(-200)+2*20000**2*exp(-250)),'1e-24')
 test('earlier tail',B('9.22022')*20000**5*Box(20000).fn('sqrt')*exp(B('-.8476836')*Box(20000).fn('sqrt'))+2*20000**6*exp(-10000),'1e-26')
 test('digamma one',log((B(1)/2+11/H)/(2*pi))/4+1/F(10**9),'-0.45')
 test('digamma two',log((B(1)+11/H)/(2*pi))/4+1/F(10**9),'-0.28')
 test('ratio for small n',B('.92')*10/L-log(2),0)
 test('Cauchy weight low q',B('1.001')*(1+F('.004')**2)/(1+F('.004')/2),1)
 test('Cauchy weight high q',B('1.001')*(1+F('.034')**2)/(1+F('.034')/2),1)
 a,b,d=F('.54'),F('.47'),F('.209')
 test('at most one',Box(1-F('.23')*b)/(2*b*((2*a-b)*(1/(a+d)-F('.25')+F('.45')/140)**2-F('.25')+F('.36')/140)),2)
 z=json.loads((Path(__file__).resolve().parents[1]/'study/dens.json').read_text())
 for t,v in [(540,'.07843'),(4000,'1e-8')]:test('density '+str(t),Box(F(z['R5-179'][str(t)][0],10**30)),v)
 test('early theta',B('1.95')*42**4*exp(-21),'.19')
 for i,j in [(43,60),(60,540)]:
  test('CH '+str(i),B('1.0472e-12')*j**4+116*i**4*exp(-F(i,2)),'.19')
 t=42
 test('partial summation',B('.19')+4*t**5*exp(16-t)+2*t**5*exp(21-t)/(F('.375')*42**2)+F('.19')/(t-6)+F(factorial(9)*8,3*t**5),'.21')
 test('model ceiling',2*Box(sum(F(factorial(j),43**j)for j in range(9))),'2.05')
 test('error',B('.21')*(F(43,42)**5+F('2.05')+F('.21')/43**4),'.67')
 y=[sum(factorial(i)*(comb(j,i)-(factorial(j-i) if j-i<=8 else 0)) for i in range(min(8,j)+1))for j in range(17)]
 if y[:7]!=[0,0,0,0,1,14,145] or min(y[6:15])<=0 or y[-2:]!=[-110534324,-1042789183] or 145*43**10+43*y[-2]+y[-1]<=0:raise ValueError(y)
 return dict(coefficients=y,limits=out)
if __name__=='__main__':print(json.dumps(check(),indent=1,sort_keys=True))
