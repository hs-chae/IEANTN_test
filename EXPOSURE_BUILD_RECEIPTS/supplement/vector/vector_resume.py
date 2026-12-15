# Copyright (c) 2026 IEANTN contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: OpenAI (Codex)
"""Resume a checked 4057 build via MomentPNT's official --base-run input.
The adapter is generated OUTSIDE the locked solution. We check the exact
diff and retain it. No change to the source/control/axiom checks or pins.
"""
import difflib,hashlib,json,os,sys,subprocess
from pathlib import Path
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
p,base,env,work=map(lambda a:Path(a).resolve(),sys.argv[1:])
if any(work.is_relative_to(a)for a in (p,base,env)) or any(work.iterdir()):
    raise ValueError("fresh work directory required")
src=p/'reproduce.py'
if sha(src)!='f18ce5983d11b653ca64b85f040b2d616d6c15b5bfce406c8a6a991e03458dfd':
    raise ValueError("unexpected vector driver")
if sha(Path('/usr/bin/ld'))!='58937fc20c21e147883b4fdaa0fc7438a8e8f2bb886cfcaa4896100ca91139e7':
    raise ValueError("unexpected linker")
if json.loads((base/'RECEIPT.json').read_text())['status']!='PASS4057_FRESH_SOURCE_MAIN_OBSERVED_RATIONAL_ANT':
    raise ValueError("invalid base status")
original=src.read_text()
modified=original
for needle,replacement in [
  ("P=Path(__file__).resolve().parent","P=Path("+repr(str(p))+")"),
  ("'--jobs','8'])","'--jobs','8','--base-run',"+repr(str(base))+"])"),
  ("FRESH_FULL_SOURCE_PARENT_PLUS_APPEND","VALIDATED_4057_BASE_RUN_THEN_FRESH_429_AND_VECTOR_APPEND")]:
    if modified.count(needle)!=1:raise ValueError("unexpected change site")
    modified=modified.replace(needle,replacement)
new=work/'resume.py'
new.write_text(modified)
(work/'resume.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True),modified.splitlines(True),fromfile='reproduce.py',tofile='resume.py')))
cmd=[sys.executable,'-I','-B',str(new),'--environment',str(env),'--out',str(work/'replay'),'--jobs','4']
receipt={'base_receipt':sha(base/'RECEIPT.json'),'environment':sha(env),'driver':sha(src),'adapter':sha(new),'ld':sha(Path('/usr/bin/ld')),'command':cmd}
(work/'inputs.json').write_text(json.dumps(receipt,indent=2)+'\n')
subprocess.run(cmd,check=True)
out=work/'replay'
for f in [base/'RECEIPT.json',out/'fresh4486/RECEIPT.json',out/'RECEIPT.json']:
    print(sha(f),f,json.loads(f.read_text())['status'])
if receipt['base_receipt']!=sha(base/'RECEIPT.json') or sha(new)!=receipt['adapter']:
    raise ValueError("inputs changed")
