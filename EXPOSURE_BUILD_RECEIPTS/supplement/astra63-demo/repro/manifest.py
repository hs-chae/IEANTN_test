"""Verify an extracted bundle. Treat the manifest and repository revision as external commitments."""
from pathlib import Path
import hashlib,re,sys
base=Path(__file__).resolve().parents[1]
file=base/'SHA256SUMS'
def current():
 for f in sorted(base.rglob('*')):
  if f.is_symlink():raise ValueError(f)
  if f.is_file() and f!=file:
   yield hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.relative_to(base).as_posix()+'\n'
s=''.join(current())
if sys.argv[1:]==['--list']:print(s,end='')
elif len(sys.argv)!=1 or s!=file.read_text():raise ValueError('File set or bytes differ')
else:print(len(s.splitlines()),'files verified')
