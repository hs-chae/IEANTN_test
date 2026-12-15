# Copyright (c) 2026 IEANTN contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: OpenAI (Codex)
# Restore the immutable independent solution layout without two tracked copies.
from pathlib import Path
import hashlib,sys,shutil,json
root=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
p=root/'Solutions/SourceVectorPNT.v1';parent=root/'Solutions/MomentPNT.v1'
lock=p/'SOURCE_PACKAGE_LOCK.json'; rows=json.loads(lock.read_text())['files']
if out.is_relative_to(root) or len(rows)!=8152 or len({a['path']for a in rows})!=8152:raise ValueError('destination or file population')
out.mkdir(exist_ok=False);count=0
for row in rows:
 rel=Path(row['path'])
 if rel.is_absolute() or '..'in rel.parts:raise ValueError('path')
 src=p/rel
 if not src.is_file():src=parent/rel;count+=1
 if src.is_symlink() or src.stat().st_size!=row['bytes'] or hashlib.sha256(src.read_bytes()).hexdigest()!=row['sha256']:raise ValueError(str(rel))
 target=out/rel;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,target)
shutil.copyfile(lock,out/lock.name)
print(json.dumps({'files':len(rows)+1,'reused':count,'lock_sha256':hashlib.sha256(lock.read_bytes()).hexdigest()}))
