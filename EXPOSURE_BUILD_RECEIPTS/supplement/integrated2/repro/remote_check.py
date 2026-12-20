"""Offline checks against the blinded commitment and dated control files."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def verify():
 h=load(study/'mathlock.json')
 need(set('study/adjudication.json study/alternative.json study/scores.json study/reviews.json.gz study/recheck.json.gz study/masked.json.gz study/packets.json study/projections.json repro/score.py repro/contrast.py repro/symbol.py repro/sensitivity.py'.split())<=set(h),'commitment scope')
 for name,b in h.items():
  p=base/name
  need(p.resolve()==p and p.is_relative_to(base)and '..' not in Path(name).parts and digest(p.read_bytes())==b,'changed '+name)
 print(len(h),'masked hashes verified')
if __name__=='__main__':verify()
