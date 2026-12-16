"""Exact interval comparisons for the capped slope on the whole real ray."""
from pathlib import Path
import sys,json,hashlib,math
from fractions import Fraction as F
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'envelope'))
from refine import need,ln,D,E,T,bound,less,val,pairmax,pairmin
def cond(t):
 return int(t*T),int(t*T)
def point(a,b,k,jump=False):
 l=ln(k)+(D if jump else 0)
 low,hi=val(a,b,k,jump)
 need(T<=low and 26*D<l and l+50000<32*D)
 return ((low-T)*l//D,(hi-T)*(l+50000)//D+1)
def analytic():
 def exp(x):
  from math import factorial as f
  v=sum(x**j/f(j) for j in range(201))
  need(0<x<60)
  return v,v+2*x**201/f(201)
 a=F('31.44');b=F('43.749')
 need(exp(a)[1]<(30<<23)*184320 and exp(b)[1]<10**19)
 need(exp(F(1))[1]<F('1.64873')**2)
 def atan(z,k):return sum((-1)**i*z**(2*i+1)/(2*i+1)for i in range(k))
 need(4*(4*atan(F(1,5),6)-atan(F(1,239),3))>F('3.1415'))
 c=json.loads((p.parent/'checks/tail.json').read_text())['coefficients']
 need(c==[1,14,145,1412,13985,145450,1610021,19063832])
 B=sum(math.factorial(i)/b**i for i in range(16))+2*math.factorial(15)/b**15
 u=(2*B+b**2/(25*exp(b/2)[0])+F('1.64873')*(1-1/b))/F('25.132')
 for t,k,A in [(a,4,F('3.61')),(b,6,u)]:
  need(t>2*(k+7))
  need(sum(F(c[i])/t**(i-1)for i in range(1,8))-A*t**(k+1)/exp(t/2)[0]>F('4.14'))
def main(f):
 analytic()
 N=331318235737
 upper=cond(F('4.14'))
 beta=121885167413
 cap=upper;rows=[];last=184320*(30<<23)
 cuts={j:cond(F(j,100))for j in [1,10,50,100,150,200,210,250,300,350,400,410,414]}
 results={};mass=[0,0];contrib=0
 lines=f.read_text().splitlines()
 for line in lines:
  x,a,b,n,*s=map(int,line.split())
  need(N<=x<n<=last and s==sorted(set(s)))
  last=x;r=[]
  for j in s:
   if (E+1)*j<x*D:b+=1
   elif E*j>n*D:pass
   else:
    need(x*D<E*j<(E+1)*j<n*D);r.append(j)
  if x==N:
   need(r==[beta]and (a,b)==(13001277871,4978637261)and n==331318235749)
   b+=1;r=[]
   v=point(a,b,beta,True)
   initial=v
  else:v=point(a,b,x)
  if less(cap,v):continue
  need(less(v,cap))
  rows.append([x,a,b,n,*r])
  targets={k:t for k,t in cuts.items()if less(v,t)and (less(t,cap)or cap==t==upper)}
  for k in targets:results[k]=['open',x,a,b,n]
  for j in r:
   lo=point(a,b,j,True);b+=1;hi=point(a,b,j,True)
   if less(cap,lo):continue
   need(less(lo,cap)and less(lo,hi))
   end=pairmin(cap,hi)
   mass[0]+=end[0]-lo[1];mass[1]+=end[1]-lo[0];contrib+=1
   for k,t in targets.items():
    need(less(t,lo)or less(hi,t)or less(lo,t)and less(t,hi))
    if less(lo,t)and less(t,hi):results[k]=['included',j]
    if less(hi,t):results[k]=['open',x,a,b,n]
  need(less(cap,point(a,b,n)))
  cap=v
 need(last==N and set(cuts)==set(results))
 need(rows[0][0]>N)
 rows.reverse()
 table=''.join(' '.join(map(str,r))+'\n'for r in rows)
 if len(sys.argv)==3:
  need(sys.argv[2]=='--table');sys.stdout.write(table);return
 print(json.dumps(dict(rows=len(rows),candidates=len(lines),source=hashlib.sha256(f.read_bytes()).hexdigest(),table=hashlib.sha256(table.encode()).hexdigest(),first=rows[0],initial=bound(initial),minimum=bound(cap),last=rows[-1],mass_excluding_initial_jump=bound(mass),contributions=contrib,cuts=results),indent=1))
if __name__=='__main__':main(Path(sys.argv[1]))
