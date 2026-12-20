"""Repeat the two submitted local lemma checks in the offline tool view."""
from pathlib import Path
import sys,subprocess as sp,secrets
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
def check(root):
 cfg=load(base/'freeze.json');launcher=root/'tools/isolated_compute.py'
 need(digest(launcher.read_bytes())==cfg['files']['tools/isolated_compute.py'],'sandbox')
 s=load(study/'sources.json.gz');records=[]
 for k,f,h in [('R5-NL-0','Costs.lean','higher_step'),('R6-NL-0','Reciprocal.lean','remainder_bound')]:
  sha=s['dirs'][k][-1][f];b=s['objects'][sha].encode()
  need(digest(b)==sha and b'#print axioms '+h.encode()in b,'file')
  w=root/'compute/work'/('lemma-'+secrets.token_hex(12));w.mkdir()
  (w/f).write_bytes(b)
  p=sp.run(['/usr/bin/python3','-I',launcher,'--work',w,'--timeout','300','--','lean',f],capture_output=True,cwd=root,timeout=360)
  if p.returncode or not re.search("'"+h+r"' depends on axioms: \[propext, Classical.choice, Quot.sound\]",p.stdout.decode()):raise ValueError((p.returncode,p.stdout[-360:],p.stderr[-240:]))
  records.append([k,f,sha,p.stdout.decode().strip(),digest(p.stderr)])
 return records
if __name__=='__main__':
 s=json.dumps(check(Path(sys.argv[1]).resolve()),indent=1)
 if sys.argv[2:]==['--show']:print(s)
 else:need(s+'\n'==(study/'lemmas.json').read_text(),'lemma output');print('Two local lemma axiom checks match.')
