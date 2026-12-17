from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from paper_service import *
import concurrent.futures
def check(q):
 with TemporaryDirectory(dir=ROOT/'scratch')as d:
  try:
   v,a=isolated(q,Path(d))
   print(q,v['status'],v.get('clean'),str(v.get('entries',[v.get('paper',{})])[0].get('title',''))[:100],len(a),len(v.get('entries',[])),flush=True)
   if v['status']=='review':print(a,flush=True)
  except Exception as e:print(q,str(e)[:550],flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=2)as p:
 list(p.map(check,sys.argv[1:]or['_probe_','semantic: Are there primes between two consecutive powers?', 'theorem: pi(x) prime counting error term log x','search: highly abundant numbers', 'abstract: 2403.11814','paper: 2009.13791v1','references: W1512503533','citations: W1512503533','related: W1512503533','https://example.org']))

