#!/usr/bin/python3
"""Untrusted kernel postcheck proposals: signed .05 and prime-left 2.09.
All prefix words originate in the unchanged source-verified theta program.
Lean compilation, actual source-prefix association and final audit are required.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path

def need(test,message):
    if not test:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def pairs(rows):
    result={}
    for key,value in rows:
        need(key not in result,'Duplicate JSON key')
        result[key]=value
    return result

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--traces',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    need(not os.path.lexists(args.out),'Fresh output required')
    generation=args.traces/'GENERATION.json'
    data=json.loads(generation.read_text(),object_pairs_hook=pairs,
      parse_constant=lambda _: (_ for _ in ()).throw(ValueError('Nonfinite JSON')))
    need(data['cutoff']==12000 and len(data['blocks'])==126,'Complete frozen C partition required')
    args.out.mkdir(parents=True)
    header='/-\nCopyright (c) 2026 IEANTN contributors. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: OpenAI (Codex)\n-/\n'
    rows=[]
    for worker in range(4):
        source=header+'import ButheThetaSigned\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace ButheRepair.ThetaPV.Signed.Verified\n'
        for block in data['blocks'][worker::4]:
            state=block['before']
            source+=f'theorem p{block["start"]} : block {block["length"]} {block["start"]} ({state[0]},{state[1]}) = true := by\n  decide +kernel\n#print axioms p{block["start"]}\n'
        source+='end ButheRepair.ThetaPV.Signed.Verified\n'
        path=args.out/f'ButheThetaSignedChunk{worker}.lean'
        path.write_text(source)
        rows.append({'module':path.stem,'source':str(path),'sha256':sha(path),
          'facts':len(data['blocks'][worker::4])})
    receipt={'status':'UNTRUSTED_KERNEL_POSTCHECKS_NOT_A_NEW_C_PROGRAM',
      'signed_onset':1000,'signed_coefficient':'1/20','prime_left_coefficient':'209/100',
      'trace_generation_sha256':sha(generation),'generator_sha256':sha(Path(__file__)),
      'rows':rows}
    (args.out/'GENERATION.json').write_text(json.dumps(receipt,indent=2,allow_nan=False)+'\n')

if __name__=='__main__':
    main()
