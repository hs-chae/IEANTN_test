"""Content triage for two proposed policies, never a permission to mount files."""
from pathlib import Path
import gzip,json,collections,sys,os,re,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ledger import science,tree,reader
target=re.compile(r'(?i)(?:^|/)(?:Lcm[./]v[12](?:/|$)|Lcm/V2ToV1|LCMSourcePV\.v1|DudekPlatt[./]|Ramanujan(?:Gap|Numerics|SourcePV)|PVRamanujan)')
history=re.compile(r'(?i)(?:^|/)(?:\.github|\.git|AGENTS\.md|CLAUDE\.md|[A-Z_-]*(?:prompt|handoff|transcript|conversation|scoreboard|session_log)[^/]*|final.report[^/]*|private|chats?|submissions?|controller|worker[-_]?(?:logs?|results?)|browser|trial[s-]?|logs?)(?:/|$)')
markers=re.compile(rb'(?i)Ramanujan|DudekPlatt\.v|DudekPlatt/v|Highly[ _]?Abundant|highly[ _]?composite|lcmUpto_not_|Lcm[./]v[12]\b|strong[ _-]?lcm|(?:81[,_]?000|10712529|38358837683)\b')
operational=re.compile(rb'(?i)\/ryu\/|\/data\/ivy-|\/users\/|CODEX_HOME|auth\.json|discord[.]com|channel.15650|agent instructions|prompt hash|^you are |arm assignment|scoreboard|chat transcript|previous trial|research trajectories|worker prompt|agent handoff|(?:trial|session)[_-]id\b|no[- ]pv arm')
def plan(k,mode,b):
 ext=Path(k).suffix.lower()
 flags=[]
 if mode=='120000':return 'hold-link','hold-link',['symbolic-link']
 if k.endswith(('.tgz','.zip','.tar.xz','.tar.gz','.tar','.tar.bz2')):return 'inspect-members','inspect-members',['no-raw-archive']
 if k.endswith(('.pdf','/Lee2403.11814v4.txt','/Blanquer_Robles_2026.txt')):
  s='common-paper' if 'RHOnePrimeEvolution.v1/sources/' in k else 'hold-report'
  return s,s,[]
 if k.startswith(('docs/nodes/','receipts/','.github/','docs/d01-d02-repair-rerun-20261118/')) or k in ('STATE.md','GRAPH.md','AGENTS.md','CLAUDE.md','RH_CONTINUATION_HANDOFF.md') or history.search(k):
  return 'hold-history','hold-history',['recover-math' if ext in ('.lean','.c','.cpp','.h','.cu','.inc') else 'controller-only']
 if ext in ('.stderr','.stdout','.time','.resources','.log','.olean','.ilean','.png','.out','.gz','.html','.svg','.jpg','.woff2','.ttf','.blend','.o','.pyc') or b.startswith(b'\x7fELF'):return 'hold-generated','hold-generated',[]
 if target.search(k):flags.append('target-path')
 if k.endswith('IEANTN/Nodes/DudekPlatt/v3/Conclusions.lean'):flags.append('split-mainTerm')
 if k.startswith('Solutions/SourceVectorPNT.v1/'):flags.append('materialize-lock')
 if k.startswith(('IEANTN/','Tools/')) or k in ['IEANTN.lean','LICENSE','lake-manifest.json','lakefile.toml','lean-toolchain']:category='graph'
 elif ext in ('.lean','.hpp','.h','.c','.cu','.cpp','.cc','.inc','.toml') or k.endswith(('lean-toolchain','lake-manifest.json')):category='proof-program'
 elif ext in ('.py','.sh','.js','.rs','.jl','.sage','.gp','.awk'):category='inspect-tool'
 elif ext in ('.md','.tex','.rst','.bib'):category='inspect-document'
 else:category='inspect-data'
 if operational.search(b):flags.append('operational-text')
 if markers.search(b):flags.append('target-text')
 if 'operational-text' in flags:category='split-operational'
 if category=='graph' and k.endswith(('.json','.yaml')):category='rebuild-metadata'
 policy='quarantine-target' if 'target-path' in flags else 'inspect-target' if 'target-text' in flags else category
 if 'split-mainTerm' in flags:policy='split-mainTerm'
 return category,policy,flags
def main():
 n,out=map(Path,sys.argv[1:]);items=tree(n,science);table=collections.defaultdict(list)
 for k,(mode,oid) in items.items():table[oid].append((k,mode))
 res=[];stat=collections.Counter();bstat=collections.Counter()
 for oid,b in reader(n,sorted(table)):
  h=hashlib.sha256(b).hexdigest()
  for k,mode in table[oid]:
   a,c,fl=plan(k,mode,b);res.append([k,h,a,c,fl]);stat[a]+=1;bstat[c]+=1
 if len(res)!=len(items):raise ValueError('incomplete')
 encoded=''.join(json.dumps(r)+'\n' for r in sorted(res)).encode()
 if out.exists():
  if gzip.decompress(out.read_bytes())!=encoded:raise ValueError('triage drift')
 else:
  with out.open('xb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as g:g.write(encoded)
 print(json.dumps({'paths':len(res),'retention':stat,'exclusion':bstat,'uncompressed_sha256':hashlib.sha256(encoded).hexdigest()}))
if __name__=='__main__':main()
