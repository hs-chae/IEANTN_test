"""Verify exact generated and retained source/CSV locks and the resulting Lean import graph."""
from pathlib import Path
import sys,json,hashlib,collections
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prove import header
def need(ok,msg):
 if not ok:raise ValueError(msg)
def sha(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def check(science,old,fresh,toy):
 releases=science/'Solutions/RHFrontier.v1/pv/final/v2'
 m=json.loads((releases/'SOURCES.json').read_bytes())
 need(sha(releases/'SOURCES.json') in (releases/'reproduce.py').read_text(),'manifest lock')
 for x in json.loads((releases/'GENERATOR_SOURCES.json').read_bytes())['files']:
  need(sha(science/x['path'])==x['sha256'],x['path'])
 main=science/'Solutions/RH080Next.v1';inv=main/'dual/evidence/W4_N24_EXPECTED_INPUTS.json'
 need(sha(inv)=='e940c2081dab88fc308197080f5033c1f3a55ece638616e712b9367aebf67631','inventory')
 expected=json.loads(inv.read_bytes());plan=json.loads((old/'PLAN.json').read_bytes())
 for key in ['stages','n','chunk','pairs_per_module','namespace','final_module','input_sha256','producer_sha256','norm_numerator','total_abs','quad']:
  need(plan[key]==expected[key],key)
 need(len(plan['modules'])==1020 and plan['modules']==expected['generated_modules']and plan['payloads']==expected['payloads']and len(plan['payloads'])==937,'N24 original inventory')
 for x in plan['modules']+plan['payloads']:
  p=old/x['file'];need(p.stat().st_size==x['bytes']and sha(p)==x['sha256'],p)
 comp=json.loads((fresh/'PLAN.json').read_bytes())
 need(comp['payloads']==plan['payloads']and len(comp['modules'])==1022,'unchanged grouping')
 dirs={'population17':toy/'population17','old-fap17':toy/'old-fap17','old-w4-24':fresh}
 need(sha(toy/'population-input/population_fft_recursive_v3.c')==sha(science/'Solutions/RHFrontier.v1/pv/population_fft_recursive_v3.c'),'current producer instance')
 actual={};diff=[];counts=collections.Counter()
 for z in m['modules']:
  name=z['module'];group=z['group'];counts[group]+=1
  if group=='ordinary':p=science/z['repository_source']
  else:
   k=Path(z['population_generated_source']);need(k.parts[0]==group and len(k.parts)==2,k);p=dirs[group]/k.name
  need(sha(p)==z['source_sha256']and name not in actual,name)
  actual[name]=header(p.read_text())
  if set(actual[name])!=set(z['imports']):diff.append((name,list(set(actual[name])^set(z['imports']))[:3]))
 need(counts==dict(ordinary=1347,population17=37,**{'old-w4-24':1022,'old-fap17':37}),counts)
 for x in m['sidecars']:
  p=dirs[x['group']]/x['file'];need(sha(p)==x['sha256'],p)
 need(len({(x['group'],x['file'])for x in m['sidecars']})==len(m['sidecars'])==1005,'CSV')
 need(not diff,('imports differ',len(diff),diff[:5]))
 need('W4D24Final'in actual['W4FFTCertifiedNorm']and 'W4FFTCertifiedNorm'in actual['FFTW4SourceCertificate']and 'PopulationForestFinal'in actual['PopulationFFTMath'],'consumer')
 paths={'FFTW4MainNumerics':main/'pv/lean/FFTW4MainNumerics.lean','CanonicalW4NormNodeSolution':main/'explicit/CanonicalW4NormNodeSolution.lean','W4FourierNorm.v1':science/'Solutions/W4FourierNorm.v1/Solution.lean'}
 links={}
 for (name,p),child in zip(paths.items(),['FFTW4SourceCertificate','FFTW4MainNumerics','CanonicalW4NormNodeSolution']):
  need(child in header(p.read_text()),(name,child));links[name]=sha(p)
 external={x for links1 in actual.values()for x in links1 if x not in actual}
 extra=sorted(set(x.split('.')[0]for x in external)-{'Mathlib','Batteries','Aesop','ProofWidgets','Qq','Plausible','Lean','Init','Std','Lake','ImportGraph','LeanSearchClient'})
 need(not extra,('unresolved',extra[:6]))
 print(json.dumps(dict(ordinary_sources=1347,regenerated_sources=1096,csv=1005,original_W4_sources=1020,original_w4_plan=sha(old/'PLAN.json'),w4_csv=937,modules=len(actual),internal_imports=sum(1 for v in actual.values()for k in v if k in actual),distinct_library_imports=len(external),extra_lean_sources=links,n24_inventory=sha(inv),manifest=sha(releases/'SOURCES.json'),scope='File identity and syntactic import resolution. No kernel or C correctness acceptance.'),sort_keys=True))
if __name__=='__main__':check(*map(Path,sys.argv[1:]))
