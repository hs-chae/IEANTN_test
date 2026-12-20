"""Recover the claimed finite 1..361 constant tradeoff from the integer-only exclusion. Global interpretation needs the bridge."""
from pathlib import Path
import json,sys,math
from fractions import Fraction as F
def need(b):
 if not b:raise ValueError('unexpected finite record')
def calculate():
 p=Path(__file__).resolve().parents[1]/'study'
 r=[json.loads(l)for f in ['divisor.jsonl','more-divisors.jsonl']for l in(p/f).read_bytes().splitlines()]
 seen=sorted({a**b for a in range(2,212) if all(a%d for d in range(2,math.isqrt(a)+1))for b in range(1,8) if a**b<=211}|{361})
 need([x['n'] for x in r]==seen)
 d={}
 for x in r:
  n=x['n'];top=x['top']
  need(len(top)==x['count'] and x['ties']==0)
  d[n]=[F(v)for v,m in top]
  need(d[n]==sorted(d[n],reverse=True)and len(set(m for v,m in top))==len(top)and all(y>0 for y in d[n]))
 need(len(d[361])==46 and d[361][0]<F(1,4))
 result={}
 for N in range(1,362):
  rows=[d[361]]
  if N==1:rows.append([])
  for j,k in zip(seen[:-1],seen[1:-1]+[223]):
   if N<k:rows.append([a*max(j,N)/j for a in d[j]])
  result[N]=[str(min(col))for col in zip(*rows)]
 need(result[172]==[]and len(result[173])==2 and len(result[178])==2 and len(result[179])==3 and result[179][-1]=='1009075/13718133')
 need(all(result[n]==result[361]for n in range(223,362)))
 return result
if __name__=='__main__':print(json.dumps(calculate(),separators=(',',':')))
