"""Extract a coherent Lean closure from the sealed tree and independently verify import identities."""
import json,gzip,hashlib,sys,shutil
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prove import header
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def need(ok,msg):
 if not ok:raise ValueError(msg)
def main(science,bundle,out):
 a=json.loads((bundle/'closure.json').read_bytes())
 bank=next(science.rglob('COMMON_BANK_IDENTITY.json'))
 need(sha(bank)=='c7b5927d2c9cb73e400c42915041f69faf65d659ac3e894c8ba6e7ee4c305d2c','bank')
 expected={x['module']:x['source_sha256'] for x in json.loads(bank.read_bytes())}
 om=next(science.rglob('NUMERICAL_SOURCE_REGENERATION_OMISSIONS.json'));need(sha(om)==a['omissions'],'generators')
 generated={x['module']:x for x in json.loads(om.read_bytes())['sources']}
 edits={'SynergyPosthocTheta.SealedH02': ['f9377cc7f8a3b9123f11f048a4b0595e73c8429b9758a818241751e6d878efc3', '4a70c20c2cfefbeb1df24d03df432e51b8fa1edd43f0f0fa982fa64e4186655a'], 'SynergyPosthocTheta.SourceProfiles': ['3ce5142180267488abfdfa1292137dde911f273b8140a2dbfd1e5372f83accf5', '6bd3a455e0d1fe41aec01f2040c26f1c24ba983f7622dabb2b486c5257ea6e76'], 'SynergyPosthocTheta.Transport': ['7ebb80c2e64778e8fc4dc349386090d0b7789a3d4feb23a950bfc08cd290e9da', 'f58397e7396bc140fe5f8860157a25d4999c292b4e8e80ea4123de71146b877b']}
 need(a['comment_edits']==edits and not set(edits)&set(a['order']),'comment-only variants')
 ref={}
 for v in gzip.open(bundle/'bank.jsonl.gz'):
  k,h,src=json.loads(v)
  need(k not in ref and ([expected[k],h]==edits[k] if k in edits else h==expected[k]) and sha(science/src)==h,k);ref[k]=src
 detail={'Applications':'Solutions/QRHPropagation.v1/Applications.lean','ScopedIO.TextWorldRuntime':'Solutions/ScopedWinnerSourcePV.v1/evidence/heldout-20261115-v5/scoped/stdio-v1/lean/ScopedIO/TextWorldRuntime.lean'}
 need(set(expected)==set(ref)|set(generated)|set(detail)and (len(expected),len(ref),len(generated))==(14881,10506,4373),'partition')
 for k,h,actual in a['variants']:need(k in detail and h==expected[k] and actual!=h and sha(science/detail[k])==actual,k)
 for k,x in generated.items():need(x['sha256']==expected[k]and all(i in ref or i in generated for i in x['imports']),k)
 need(len(a['fixed'])==36 and set(a['fixed'])<=set(a['roots']),'roots')
 mods=a['order'];need(set(a['roots'])<=set(mods),'root coverage')
 out.mkdir(exist_ok=False)
 visited=set()
 for k,src in mods.items():
  f=science/src;need(ref[k]==src,k);dest=out/(k.replace('.','/')+'.lean')
  need(dest.resolve().is_relative_to(out.resolve()),k)
  for v in header(f.read_text()):
   need(v in visited or v in generated or (v in a['library_imports'] and v.split('.')[0] in {'Lean','Mathlib','Std','Batteries','Aesop','ProofWidgets','Qq','Plausible','Init','Lake','ImportGraph','LeanSearchClient'}),(k,v))
  dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,dest);visited.add(k)
 print('exact',len(ref)-len(edits),'comment variants',len(edits),'generated',len(generated),'explicit variants',len(detail),'checker dependency files',len(visited))
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
