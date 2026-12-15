"""Rehearse the graph-only exclusion transformation without selecting a policy or making a trial input."""
import sys,re,json,gzip,shutil,hashlib
from pathlib import Path
def target(key):return key.startswith(('DudekPlatt.','Lcm.v1.','Lcm.v2.','RamanujanGap.','RamanujanNumerics.'))
def scrub(s):
 # Remove comments with direct target references only in the relevant graph sources.
 risk=re.compile(r'(?i)ramanujan|highly.?abundant|\bLcm\.v[12]\b|DudekPlatt\.v|lcmUpto_not_')
 out=[];i=0
 while i<len(s):
  if s.startswith('/-',i):
   j=i+2;depth=1
   while j<len(s) and depth:
    if s.startswith('/-',j):depth+=1;j+=2
    elif s.startswith('-/',j):depth-=1;j+=2
    else:j+=1
   if depth:raise ValueError('unterminated comment')
   out.append((' ' + '\n'*s[i:j].count('\n')) if risk.search(s[i:j]) else s[i:j]);i=j
  elif s.startswith('--',i):
   j=s.find('\n',i);j=len(s) if j<0 else j
   if not risk.search(s[i:j]):out.append(s[i:j])
   i=j
  elif s[i]=='"':
   j=i+1
   while j<len(s) and s[j]!='"':j+=2 if s[j]=='\\' else 1
   out.append(s[i:j+1]);i=j+1
  else:out.append(s[i]);i+=1
 result=''.join(out)
 if risk.search(result):raise ValueError('residual reference '+str(risk.search(result)))
 return result
def transform(k,s):
 if k in ['IEANTN/Nodes.lean','IEANTN/Bridges.lean']:
  s=''.join(l for l in s.splitlines(keepends=True) if not re.match(r'import IEANTN\.(?:Nodes\.(?:Lcm\.v[12]|RamanujanGap|RamanujanNumerics|DudekPlatt)|Bridges\.(?:Lcm|DudekPlatt))\.',l))
 if 'DudekPlatt.v3' in s:
  s=s.replace('IEANTN.Nodes.DudekPlatt.v3.Conclusions','IEANTN.Vocabulary.PrimeSeries').replace('DudekPlatt.v3.mainTerm','IEANTN.PrimeSeries.mainTerm').replace('open Real IEANTN DudekPlatt.v3','open Real IEANTN IEANTN.PrimeSeries')
 return scrub(s)
def main():
 n,out,gpath=map(Path,sys.argv[1:]);out.mkdir(exist_ok=False);g=json.load(gzip.open(gpath))
 keep={k:r for k,r in g['conclusions'].items() if not target(k)}
 if any(target(d) for v in keep.values() for d in v['closure']):raise ValueError('lost premise')
 s=(n/'IEANTN/Nodes/DudekPlatt/v3/Conclusions.lean').read_text()
 header=s[:s.index('/-!')];body=s[s.index('noncomputable def mainTerm'):].split('\n\n')[0]
 v=out/'IEANTN/Vocabulary/PrimeSeries.lean';v.parent.mkdir(parents=True);v.write_text(header+'namespace IEANTN.PrimeSeries\n'+body+'\nend IEANTN.PrimeSeries\n')
 changed=[];removed=[]
 for p in [n/'IEANTN.lean',*sorted((n/'IEANTN').rglob('*.lean'))]:
  k=p.relative_to(n).as_posix()
  if re.match(r'IEANTN/(?:Nodes/(?:Lcm/v[12]|RamanujanGap|RamanujanNumerics|DudekPlatt)|Bridges/(?:Lcm|DudekPlatt))/',k):
   removed.append(k);continue
  src=p.read_text()
  try:text=transform(k,src)
  except ValueError as e:raise ValueError(k) from e
  dst=out/k;dst.parent.mkdir(exist_ok=True,parents=True);dst.write_text(text)
  if src!=text:changed.append(k)
 for k in ['lean-toolchain','lake-manifest.json','lakefile.toml','LICENSE']:shutil.copyfile(n/k,out/k)
 (out/'.lake').mkdir();(out/'.lake/packages').symlink_to((n/'.lake/packages').resolve(),target_is_directory=True)
 result=dict(removed=removed,changed=changed,added=v.relative_to(out).as_posix(),kept=len(keep),graph=keep)
 (out.parent/(out.name+'.json')).write_text(json.dumps(result,indent=1)+'\n')
 print(len(g['conclusions'])-len(keep),len(keep),len(changed),len(removed))
if __name__=='__main__':main()
