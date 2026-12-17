import sys,os,json,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'scholar'))
from filtering import *
import service
exec_src=Path('tools/scholar/service.py').read_text().replace('/model/','control/model/')
scope={'__name__':'study'};exec(compile(exec_src,'service.py','exec'),scope)
from concurrent.futures import ThreadPoolExecutor
def check(f):
 try:
  pdf=Path('corpus/common')/f['name'];t=pdf.with_suffix('.txt').read_bytes();p=pdf.read_bytes()
  if hashlib.sha256(p).hexdigest()!=f['sha256'] or hashlib.sha256(t).hexdigest()!=f['text_sha256']:raise ValueError('hash')
  document(p,t);audit_content(t.decode(),scope['vectors']);verify(json.dumps(f))
  return (f['name'],'passed',f['sha256'],f['text_sha256'])
 except Exception as e:return (f['name'],'failed',str(e))
if __name__=='__main__':
 os.environ['TOKENIZERS_PARALLELISM']='false'
 with ThreadPoolExecutor(1)as ex:
  checks=list(ex.map(check,json.loads(Path('corpus/common/catalogue.json').read_bytes())['files']))
 print([x for x in checks if x[1]!='passed'])
 if len(checks)!=35 or any(x[1]!='passed'for x in checks):raise ValueError('closed')
 Path('receipts/common.json').write_text(json.dumps(checks))
