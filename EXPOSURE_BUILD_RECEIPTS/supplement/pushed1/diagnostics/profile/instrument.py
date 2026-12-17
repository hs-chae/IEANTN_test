"""In a fresh copy of this directory, record candidate identities for independent verification."""
from pathlib import Path
def inject(name,old,new):
 f=Path(name)
 s=f.read_text()
 if s.count(old)!=1:raise ValueError('source drift')
 f.write_text(s.replace(old,new))
inject('L.py','    k-=1','''    if k==3:
     with open('witnesses','a')as z:print('B',n,D,A,file=z)
    k-=1''')
inject('many.py','if len(c)==46 and all(x>y for x,y in zip(c,W)):break','''if len(c)==46 and all(x>y for x,y in zip(c,W)):
   with open('witnesses','a')as z:
    for _,a,d in o:print('P',n,a,d,file=z)
   break''')
inject('more.py','if len(c)<46 or not all(x>y for x,y in zip(c,W)):print(n,len(c))','''if len(c)<46 or not all(x>y for x,y in zip(c,W)):print(n,len(c))
 with open('witnesses','a')as z:
  if n==256:
   for v in row(n):print('P',n,v.numerator,v.denominator,file=z)
  else:
   for _,a,d in o:print('P',n,a,d,file=z)''')
