import hashlib,re,subprocess as sp
from pathlib import Path
root=Path('scratch/original')
base='https://alexkontorovich.github.io/PrimeNumberTheoremAnd/'
def get(url,p):
 if not p.is_file():sp.run(['curl','--retry','2','-fsSL',url,'-o',p],check=True)
 return [url,p.name,p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest()]
files=['index.html','dep_graph_document.html']+sorted(set(re.findall(r'href="([\w-]+\.html)',(root/'index.html').read_text()))-{'index.html','dep_graph_document.html'})
import json
entries=[get(base+'blueprint/'+f,root/f) for f in files]
entries+=[get(base+'blueprint.pdf',root/'blueprint.pdf')]
Path('receipts/upstream.json').write_text(json.dumps(entries,indent=1)+'\n')
