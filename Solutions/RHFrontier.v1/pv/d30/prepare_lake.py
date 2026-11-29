#!/usr/bin/env python3
"""Materialize the fixed D30 main proof sources; compile no proof objects.

Original sources remain byte-for-byte in the source archive. Derived public Lean
sources add only a copyright header where missing. All120 original mathematical
declarations, source code, ASTs, algorithms and numerical parameters are fixed.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import tarfile

HERE=Path(__file__).resolve().parent
ARCHIVE_SHA='2d16dd012201a60b23bb52188508d1b3144863aeac6e24df8e2429f05a72b6a0'
HEADER='''/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier independent verification
-/
'''
FOUNDATIONS=['Psi2Log','Psi2Model','Psi2Endpoint','Psi2Syntax','Psi2Run','Psi2Trace']

def need(ok,message):
    if not ok:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--out',type=Path,default=HERE/'lean')
    a=ap.parse_args()
    archive=HERE/'locked-inputs.tar.gz'
    need(digest(archive.read_bytes())==ARCHIVE_SHA,'source archive changed')
    with tarfile.open(fileobj=io.BytesIO(archive.read_bytes()),mode='r:gz')as tar:
        def read(name):
            item=tar.getmember(name)
            need(item.isfile(),'archive source is not a file')
            stream=tar.extractfile(item)
            need(stream is not None,'missing source')
            return stream.read()
        selected={name:read('selected/'+name+'.lean')for name in
                  FOUNDATIONS+['Psi2Certificate']}
    original=selected['Psi2Certificate'].decode('utf-8')
    start=original.index('theorem b2 :');end=original.index('theorem all_cells')
    leaves=[s for s in original[start:end].splitlines(keepends=True)if s.strip()]
    need(len(leaves)==120,'exact120 original source execution leaves required')
    generated={name:data for name,data in selected.items()if name!='Psi2Certificate'}
    shards=['D30Psi2Shard'+str(i)for i in range(4)]
    for i,name in enumerate(shards):
        text=HEADER+original[:start]+''.join(leaves[i::4])+'end Psi2.Verified\n'
        generated[name]=text.encode()
    joined=HEADER+''.join('import '+name+'\n'for name in shards)
    joined+=original[original.index('set_option'):start]+original[end:]
    generated['Psi2Certificate']=joined.encode()
    a.out.mkdir(parents=True,exist_ok=True)
    rows=[]
    for name,source in generated.items():
        derived=source if source.startswith(b'/-\nCopyright')else HEADER.encode()+source
        target=a.out/(name+'.lean')
        if target.exists():
            need(target.read_bytes()==derived,'refusing changed generated source: '+name)
        else:
            temp=target.with_suffix('.lean.tmp')
            with temp.open('xb')as stream:
                stream.write(derived)
            try:
                os.link(temp,target)
            finally:
                temp.unlink()
        rows.append({'module':name,'source':str(target),'source_sha256':digest(derived),
                     'unchanged_body_sha256':digest(source),'header_only_change':source!=derived})
    result={'status':'GENERATED_D30_MAIN11_SOURCES_NO_PROOF_ACCEPTANCE',
            'archive_sha256':ARCHIVE_SHA,'module_count':11,'rows':rows,
            'source_program_and_mathematical_claims_unchanged':True,
            'optional_source_log_and_tighter_kernel_model_excluded':True}
    (a.out/'D30_GENERATED_SOURCES.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])

if __name__=='__main__':
    main()
