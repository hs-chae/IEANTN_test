"""Rational numerical obligations for the large-n transfer."""
from fractions import Fraction as q
from math import factorial,comb
def check(ok):
 if not ok:raise ArithmeticError('large n inequality')
def enclose(t):
 t=q(t)
 check(0<=t<=20)
 z=sum(t**i/factorial(i) for i in range(101))
 return z,z+2*t**101/factorial(101)
L,H=q('18.4'),q('18.5')
N=10**8
check(enclose(L)[1]<N<enclose(H)[0])
check(enclose('.2')[0]>q('1.22') and q('.95')*enclose('.052')[0]>1)
check(q('20.83')/(L/2)**3<q('.029') and q('20.83')/(L-q('.052'))**3<q('.004'))
check(q('.22')-q('.029')*q('2.22')>q('.155') and q('.155')*L>q('.30')*(L/2+q('.2')))
check(q('.05')-q('.004')*q('1.95')>q('.042'))
check(q('.042')*N/H>227000 and q('.042')*10000>q('.30'))
k=40*int(q('.0075')*10000/H)
check(k==160 and q('.525')*k==84)
check(q('.025')*k>2 and k*(q('.025')*L-q('.525')*q('.052')-q('.2'))>2*L)
check(q('.670')*(q('1.22')**2+q('1.22')/10000+q(1,N))<1)
C=q('.670')-q('.525')/q('.95')
check((1-q(1,N))*C>q('.11736'))
check(q('.10')+q(2,N)<q('.11'))
r=89*10**6*comb(227000,84)
check(r>10**331)
print(k,84,str(q('.11736')*k-1),len(str(r))-1)

