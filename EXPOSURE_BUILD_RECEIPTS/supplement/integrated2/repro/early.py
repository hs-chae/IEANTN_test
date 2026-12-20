"""Check exact first starts for prime multiplicities and literal locations of the normalized earlier starts."""
from pathlib import Path
import sys,math
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def early():
 # Check 1,2 and the sharp minimum count for each starting band. Smaller bands automatically
 # excluded once the last violation has been identified. No root approximation required.
 n=2**24+25000
 sieve=bytearray(b'\1')*(n+1)
 sieve[:2]=b'\0\0'
 for i in range(2,math.isqrt(n)+1):
  if sieve[i]:sieve[i*i::i]=b'\0'*((n-i*i)//i+1)
 primes=[i for i,b in enumerate(sieve)if b]
 import bisect
 out={}
 cuts=load(base/'math/predecessor.json')
 for ell in (4,11):
  for j,h in [(20,1),(20,2)]+[(s,cuts[f'{s}-C{ell}']['minPrimes'])for s in (20,22,24)]:
   for s in range(j-1,2,-1):
    d=s**3;r=d+ell
    # A failure can first occur within a band only at its start or at a prime exit.
    A=2**s;Z=2*A
    need((Z*r+d-1)//d<n,'sieve length')
    k=bisect.bisect_right(primes,A)
    i=bisect.bisect_left(primes,Z)
    while i>=k:
     left=A if i==k else primes[i-1]
     q=primes[i+h-1]
     if q*d>r*left:
      need(q*d<r*Z,'boundary')
      out[str(ell)+'-'+str(h)]=dict(lastExit=left,prime=q,start=str(F(q*d,r)),band=s)
      break
     i-=1
    if i>=k:break
   else:raise ValueError('missing witness')
 return out
def locate():
 cuts=load(base/'math/predecessor.json')
 z=load(study/'masked.json.gz')
 claims={}
 keys=load(study/'packets.json')
 for a,p in keys.items():
  if p[1]!='B':continue
  s={'U':20,'W':22,'R':24}[p[0]]
  d=(s-1)**3
  doc=z['objects'][z['dirs'][a][3]['Proof.md']].splitlines()
  lines=[]
  for k in ('C4','D4','C11','D11'):
   x=F(cuts[f'{s}-{k}']['start'])
   labels=[str(x.numerator),str(int(x*(d+int(k[1:]))/d))]
   lines.append([i for i,l in enumerate(doc,1)if any(v in l for v in labels)])
  if all(lines):claims[a]=lines
 need({k[:3]for k in claims}==set('27a 349 a0a dc0 83f d92 e59 fdb 1ac 7f5 e46'.split()),'locations')
 return claims
if __name__=='__main__':
 z=dict(multiplicity=early(),literal=locate())
 if sys.argv[1:]==['--show']:print(json.dumps(z,indent=1))
 else:need(len(sys.argv)==1 and z==load(base/'math/early.json'),'prior events');print('Multiplicity starts and literal positions verified')
