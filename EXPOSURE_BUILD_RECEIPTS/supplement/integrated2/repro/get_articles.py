"""Pre-stage only. Never run as a participant tool or in a frozen trial."""
import json,urllib.request as web,urllib.parse as url,hashlib,sys,time,re
from pathlib import Path
dest=Path(sys.argv[1]);dest.mkdir(parents=True,exist_ok=True)
failed=[]
for m in json.loads(Path(__file__).with_name('catalogue.json').read_bytes())['files']:
 f=dest/m['name']
 if f.parent!=dest or f.suffix!='.pdf' or f.is_symlink():raise ValueError('name')
 if f.exists():
  if hashlib.sha256(f.read_bytes()).hexdigest()!=m['sha256']:raise ValueError('existing mismatch '+f.name)
  continue
 try:
  time.sleep(3)
  body=url.urlencode(m['form']).encode()if m.get('form')else None
  with web.urlopen(m['url'],data=body,timeout=120) as r:b=r.read()
  if hashlib.sha256(b).hexdigest()!=m['sha256']:raise ValueError('changed edition')
  with f.open('xb')as out:out.write(b)
 except Exception as ex:failed.append((m['name'],m['url'],str(ex)))
if failed:raise ValueError(failed)
print('80 frozen articles verified')
