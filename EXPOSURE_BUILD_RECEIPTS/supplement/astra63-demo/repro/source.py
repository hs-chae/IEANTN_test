"""Test literal equality and proof-term ancestry independently. No reliance on the participant's credit alone."""
import sys,gzip,hashlib,json,re
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import base,parse,require,sha,load
def check(root):
 src=(root/'compute/network/formal/Solutions/Lcm.v2/LcmDev.lean').read_text()
 require(sha(src.encode())=='8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e','export')
 t=src.splitlines(True)
 s=''.join(t[:378]+t[429:553])
 s=re.sub('^import IEANTN.*','import Mathlib.NumberTheory.ArithmeticFunction.Misc\n-- Adaptation: just criterion lemmas, with Mathlib imports only.',s,flags=re.M)+'end LcmDev\n'
 require(s==(base/'study/artifacts/L3-R-d-formal-0/CoreLcm.lean').read_text(),'reported transformation')
 name="σnorm_M_ge_σnorm_L'_mul"
 start=src.index('theorem Criterion.'+name)
 end=src.index('theorem Criterion.not_highlyAbundant (',start)
 lemma=src[start:end].strip()
 require(sha(lemma.encode())=='65dac516f330aa17ef946fa2dfbc4905da192bee4819bf13a08a0457ae02313c','decl')
 require(lemma in (root/'compute/network/formal/Solutions/Lcm.v1/LcmDev.lean').read_text(),'common body')
 doc=parse(gzip.decompress((base/'study/trials.json.gz').read_bytes()))
 out={}
 for v in doc['sessions']:
  if 'typed'not in v:continue
  k=v['key'];a=v['typed'];p=base/'study/artifacts'/k
  hits=[];imports=[];use=False
  for m,b in a.get('build',{}).items():
   if m=='Audit':continue
   if m=='LcmDev':imports.append(m)
   f=p/(m.replace('.','/')+'.lean')
   if not f.exists():continue
   text=f.read_text();require(sha(text.encode())==b['source'],'source link')
   if lemma in text:hits.append([f.name,text[:text.index(lemma)].count('\n')+1])
  ids=[x['id']for x in v['events']if any(n.endswith('/LcmDev.lean') and n.startswith('network/Solutions/Lcm.')for n in x['reads'])]
  if a['checked']:
   audit=(base/'study/audits'/k/'audit.log').read_bytes()
   require(sha(audit)==a['audit'],'audit')
   refs=sorted(set(re.findall(r'^LIBRARY (\S+)',audit.decode(),re.M)))
   require(refs==a['library'],'dependency trace')
   use='LcmDev.Criterion.'+name in refs
  out[k]=dict(checked=a['checked'],reads=ids,extractions=hits,imports=imports,gainInClosure=use)
 return dict(member=name,sha256=sha(lemma.encode()),length=len(lemma.encode()),trials=out)
if __name__=='__main__':
 source=check(Path(sys.argv[1]).resolve())
 if len(sys.argv)==3:
  with Path(sys.argv[2]).open('x')as f:json.dump(source,f,ensure_ascii=False,indent=1,sort_keys=True)
 else:require(source==load('study/source.json'),'source census')
 print('Cases',len(source['trials']),'with gain dependency',sum(a['gainInClosure']for a in source['trials'].values()))
