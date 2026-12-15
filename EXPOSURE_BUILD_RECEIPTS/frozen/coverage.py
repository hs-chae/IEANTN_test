"""Inventory Lean imports by suffix across projected sources. Deliberately identifies gaps without treating homonyms as proof."""
from pathlib import Path
import json,re,collections,sys,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
import prove
def main(root,path):
 by=collections.defaultdict(dict);need=collections.defaultdict(set);warnings=[]
 for f in root.rglob('*.lean'):
  k=f.relative_to(root).as_posix();b=f.read_bytes();v=b.decode()
  try:imports=prove.header(v)
  except ValueError:warnings.append(k);continue
  for j in imports:
   if j.split('.')[0]in ['Mathlib','Init','Batteries','Std','Lean','Aesop','Lake','Qq','ImportGraph','LeanSearchClient','Plausible','ProofWidgets','LeanSearchClient']:continue
   need[j].add(k)
  idx=Path(k).with_suffix('').parts;h=hashlib.sha256(b).hexdigest()
  for i in range(len(idx)):by['.'.join(idx[i:])][k]=h
 missing={k:sorted(v)for k,v in sorted(need.items()) if k not in by}
 ambiguous={k:dict(sorted(by[k].items()))for k in sorted(need)if k in by and len(set(by[k].values()))>1}
 path.write_text(json.dumps(dict(missing=missing,ambiguous=ambiguous,warning=warnings),sort_keys=True,indent=1)+'\n')
 print('imports',len(need),'missing',len(missing),'different providers',len(ambiguous),'warnings',len(warnings))
 print('most frequent omissions',collections.Counter(k.split('.')[0] for k in missing).most_common(23))
 print('largest',sorted([(len(v),k) for k,v in missing.items()],reverse=True)[:10])
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
