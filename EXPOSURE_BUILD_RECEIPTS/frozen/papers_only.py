"""Preserve historical catalogue, excluding a printed reference website from both paper mounts."""
from pathlib import Path
import json,hashlib,shutil,sys
src,out=map(Path,sys.argv[1:])
def need(v):
 if not v:raise ValueError('corpus identity')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
cat=src/'catalogue.json';need(sha(cat)=='7db538cdc133b4eed6cb938c5031e1af21069c4551cec121dfaae1897f953f02')
data=json.loads(cat.read_text())
need(set(data)=={'files','pymupdf'})
papers=[r for r in data['files']if r['name']!='Nicely_first_occurrence_2019.pdf']
need(len(papers)==27 and len(data['files'])==28)
out.mkdir(exist_ok=False)
for row in papers:
 p=src/row['name']
 for f,key in [(p,'sha256'),(p.with_suffix('.txt'),'text_sha256')]:
  need(not f.is_symlink()and f.parent==src and f.is_file()and sha(f)==row[key])
  dest=out/f.name;shutil.copyfile(f,dest)
  need(sha(dest)==row[key])
v=out/'catalogue.json';v.write_text(json.dumps({**data,'files':papers},sort_keys=True,indent=2)+'\n')
print(len(papers),sha(v))
