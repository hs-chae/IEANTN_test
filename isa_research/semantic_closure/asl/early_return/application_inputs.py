#!/usr/bin/env python3
"""Content-bind each directly imported external module to its pinned source and object."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
PIN=subprocess.check_output(['git','-C',ROOT,'rev-parse','85e317cd^{commit}'],text=True).strip()
SOURCES={
 'SemanticFP.UnpackSource':'isa_research/semantic_closure/fp/SemanticFP/UnpackSource.lean',
 'ASL.PlatformHelperSyntax':'binary_lcm/asl/ASL/PlatformHelperSyntax.lean',
 'FreshFP.FFTW':'isa_research/fp/FreshFP/FFTW.lean','FreshFP.Nu':'isa_research/fp/FreshFP/Nu.lean',
 **{'OriginalClosure.'+name:'isa_research/semantic_closure/OriginalClosure/'+name+'.lean' for name in ['NormalAddMachine','NormalVectorMachine','TinyWorkload']}}

def digest(b): return hashlib.sha256(b).hexdigest()

seen={}
for f in sorted((HERE/'EarlyReturn/Applications').glob('*.lean')):
    active=subprocess.check_output(['lean','--deps',f],text=True).splitlines()
    for name,path in SOURCES.items():
        matches=[Path(m) for m in active if m.endswith('/'+name.replace('.','/')+'.olean')]
        if len(matches)>1: raise ValueError(name)
        if matches:
            content=subprocess.check_output(['git','-C',ROOT,'show',PIN+':'+path]); object_hash=digest(matches[0].read_bytes());
            record=dict(module=name,source=path,source_sha256=digest(content),object_sha256=object_hash)
            if name in seen and seen[name]!=record: raise ValueError(name)
            seen[name]=record
if seen.keys()!=SOURCES.keys(): raise ValueError(SOURCES.keys()-seen.keys())
print(json.dumps({'original_input_commit':PIN,'direct_imports':[seen[n] for n in sorted(seen)]},indent=2))
