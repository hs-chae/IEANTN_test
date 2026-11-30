#!/usr/bin/env python3
"""Untrusted kernel-postprocessing proposals for retained source prefix words."""
import argparse,hashlib,json,os
from pathlib import Path

def need(ok,m):
 if not ok:raise ValueError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(allow_abbrev=False);ap.add_argument('--traces',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();need(not os.path.lexists(a.out),'Fresh output required');a.out.mkdir(parents=True);gp=a.traces/'GENERATION.json';g=json.loads(gp.read_text());need(len(g['blocks'])==126 and g['cutoff']==12000,'Expected complete fixed source partition');header='/-\nCopyright (c) 2026 IEANTN contributors. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: OpenAI (Codex)\n-/\n';rows=[]
 for k in range(4):
  s=header+'import ButheThetaPost\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace ButheRepair.ThetaPV.Post.Verified\n'
  for b in g['blocks'][k::4]:
   st=b['before'];s+=f'theorem p{b["start"]} : block {b["length"]} {b["start"]} ({st[0]},{st[1]}) = true := by\n  decide +kernel\n#print axioms p{b["start"]}\n'
  s+='end ButheRepair.ThetaPV.Post.Verified\n';m=f'ButheThetaPostChunk{k}';p=a.out/(m+'.lean');p.write_text(s);rows.append({'module':m,'source':str(p),'sha256':sha(p),'facts':len(g['blocks'][k::4])})
 j={'status':'UNTRUSTED_KERNEL_POSTPROCESSING_PROPOSALS_NOT_A_NEW_C_PROGRAM','trace_generation_sha256':sha(gp),'generator_sha256':sha(Path(__file__)),'rows':rows};(a.out/'GENERATION.json').write_text(json.dumps(j,indent=2)+'\n');print(j['status'])
if __name__=='__main__':main()
