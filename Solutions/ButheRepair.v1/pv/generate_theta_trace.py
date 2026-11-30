#!/usr/bin/env python3
"""Untrusted exact-integer proposals. Lean checks every source guard/body and state."""
import argparse,csv,hashlib,json,os
from pathlib import Path

def need(ok,message):
 if not ok:raise ValueError(message)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ppbase(n):
 if n<2:return 0
 p=2
 while p<=n//p:
  if n%p==0:
   while n%p==0:n//=p
   return p if n==1 else 0
  p+=1
 return n
def atanh(z):
 term=z;total=0
 for j in range(14):
  total+=term//(2*j+1);term=term*z//10**9;term=term*z//10**9
 return 2*total
def loglower(n):
 power=1;k=0
 while 2*power<=n:power*=2;k+=1
 return k*atanh(333333333)+atanh(10**9*(n-power)//(n+power))
def main():
 ap=argparse.ArgumentParser(allow_abbrev=False);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();need(not os.path.lexists(a.out),'Fresh output required');a.out.mkdir(parents=True)
 source=Path(__file__).resolve().parent/'buthe_theta_cells.c';need(source.is_file(),'Actual C source absent')
 states={1:(0,0)};lower=0;count=0
 with (a.out/'prefix-proposals.csv').open('w',newline='') as f:
  w=csv.writer(f);w.writerow(['n','lower','terms','prime_event'])
  for n in range(2,12001):
   p=ppbase(n);prime=p==n
   if prime:lower+=loglower(p);count+=1
   states[n]=(lower,count);w.writerow([n,lower,count,int(prime)])
 ends=sorted(set(range(100,12001,100))|{1008,1009,1422,1423,1426,1427});start=2;rows=[]
 header='/-\nCopyright (c) 2026 IEANTN contributors. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: OpenAI (Codex)\n-/\n'
 for i,end in enumerate(ends):
  m=f'ButheThetaChunk{i:03}';before=states[start-1];after=states[end];length=end-start+1
  text=header+'import ButheThetaTrace\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace ButheRepair.ThetaPV.Verified\nopen Execution\n'+f'theorem b{start} : chunk {length} {12996-start} {start} ({before[0]},{before[1]}) = some ({after[0]},{after[1]}) := by\n  decide +kernel\n'+f'#print axioms b{start}\nend ButheRepair.ThetaPV.Verified\n'
  path=a.out/(m+'.lean');path.write_text(text);rows.append({'module':m,'file':path.name,'sha256':sha(path),'start':start,'end':end,'length':length,'before':before,'after':after,'theorem':f'ButheRepair.ThetaPV.Verified.b{start}'})
  start=end+1
 need(start==12001,'Exact finite coverage lost');j={'status':'UNTRUSTED_PROPOSALS_NOT_PROOF_ACCEPTANCE','actual_C_source_sha256':sha(source),'generator_sha256':sha(Path(__file__)),'cutoff':12000,'starts_at':2,'blocks':rows,'prefix_proposals_sha256':sha(a.out/'prefix-proposals.csv'),'trusted_as_mathematics':False};(a.out/'GENERATION.json').write_text(json.dumps(j,indent=2)+'\n');print(json.dumps({'status':j['status'],'blocks':len(rows),'source_sha256':j['actual_C_source_sha256']}))
if __name__=='__main__':main()
