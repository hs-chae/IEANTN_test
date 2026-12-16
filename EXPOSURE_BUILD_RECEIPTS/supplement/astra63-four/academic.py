"""Standalone reproduction of the scholarly service. The controller alone runs this file.
Each invocation creates a new private directory and passes one citation through the frozen interface.
"""
import sys,os,hashlib,shutil,subprocess,json,secrets,re,argparse
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D/'tools'))
def require(value,label):
 if not value:raise ValueError(label)
def digest(path):
 with path.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def check(p,h):require(p.is_file() and not p.is_symlink() and digest(p)==h,'hash mismatch for '+p.name)
def configure(args,cfg):
 # All tool and model files pinned before use.
 for key in ['paper_service.py','scholar/legacy.py','scholar/service.py','isolated_compute.py','gate.py']:
  check(D/'tools'/key,cfg['tools'][key])
 b=D/'tools/bwrap'
 if args.bwrap:
  src=Path(args.bwrap).resolve(strict=True)
  check(src,cfg['tools']['bwrap'])
  if not b.exists():
   with src.open('rb')as r,b.open('xb')as w:shutil.copyfileobj(r,w)
   b.chmod(0o700)
 check(b,cfg['tools']['bwrap'])
 m=D/'control/model';m.mkdir(parents=True,exist_ok=True)
 for k in ('tokenizer.json','onnx/model_quantized.onnx'):
  p=m/Path(k).name;h=cfg['inputs']['model/'+p.name]
  if args.setup and not p.exists():
   src='https://huggingface.co/'+cfg['model_search'].replace('@','/resolve/')+'/'+k
   t=m/(secrets.token_hex(16)+'.tmp')
   subprocess.run(['curl','--fail','--silent','--show-error','--location','--retry','2','--max-time','180',src,'-o',t],check=True)
   check(t,h);t.replace(p)
  check(p,h)
 for folder in ['scratch','runs']:(D/folder).mkdir(mode=0o700,exist_ok=True)
def run():
 os.umask(0o077)
 p=argparse.ArgumentParser()
 p.add_argument('--bwrap');p.add_argument('--setup',action='store_true');p.add_argument('query',nargs='?')
 args=p.parse_args()
 require(sys.version_info[:2]==(3,11),'Python 3.11')
 cfg=json.loads((D/'manifest.json').read_bytes())
 configure(args,cfg)
 from paper_service import handle,isolated,sha
 if args.setup:
  from tempfile import TemporaryDirectory
  with TemporaryDirectory(dir=D/'scratch')as t:
   proof,_=isolated('_probe_',Path(t))
   require(proof['status']=='probe'and proof['clean']is True,'relay probe')
  print('Pinned files and fresh relay probe passed.')
 if not args.query:
  require(args.setup,'query or setup required')
  return
 q=args.query
 root=D/'runs'/secrets.token_hex(16);root.mkdir()
 bank,queue,papers=(root/n for n in ['cache','queue','papers'])
 for d in bank,queue,papers:d.mkdir()
 (papers/'catalogue.json').write_text('{"files":[]}')
 response=handle(q,papers,queue,bank)
 v=json.loads(response)
 audit=[json.loads(x)for x in (queue/'events.jsonl').read_bytes().splitlines()]
 if v['status']=='invalid':
  require(audit[0]['status']=='invalid' and audit[0]['query_digest']==sha(q.strip().encode()),'invalid query trace')
  print(json.dumps(v));return 2
 require(len(audit)==2 and audit[0]['request']['query']==q.strip() and audit[0]['request']['request_id']==audit[1]['request_id'],'request binding')
 require(audit[1]['verified_reply_sha256']==sha(response.encode()) and audit[1]['result']==v,'response binding')
 if v['status']=='delivered':
  doc=v['paper'];pdf=papers/Path(v['path']).name
  check(pdf,doc['sha256']);check(pdf.with_suffix('.txt'),doc['text_sha256'])
 elif v['status']=='pending bibliographic review':
  print(response);return 3
 else:
  require(v['status']in ['metadata','results','matching_papers','citations','references','related'] and v['entries'],'unknown result')
  require(all(k.get('title')and(k.get('work')or k.get('doi')or k.get('arxiv'))for k in v['entries']),'unidentified item')
 f=root/'verified.tmp'
 f.write_text(response);f.replace(root/'verified.json')
 print(json.dumps(dict(receipt=str(root.relative_to(D)),result=v),ensure_ascii=False))
if __name__=='__main__':sys.exit(run())

