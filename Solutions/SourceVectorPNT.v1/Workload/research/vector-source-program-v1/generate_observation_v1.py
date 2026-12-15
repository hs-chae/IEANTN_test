"""Propose the actual native footer; Lean independently compares the source computation."""
from pathlib import Path
import argparse,hashlib,json,math
B=Path(__file__).resolve().parent
def need(v,m):
 if not v:raise ValueError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def strict(p):
 def pairs(xs):
  d={}
  for k,v in xs:need(k not in d,'duplicateJSON');d[k]=v
  return d
 def bad(s):raise ValueError('nonfiniteJSON')
 def floating(s):
  v=float(s);need(math.isfinite(v),'overflowJSON');return v
 return json.loads(p.read_text(),object_pairs_hook=pairs,parse_float=floating,parse_constant=bad)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--run',type=Path,required=True);ap.add_argument('--source',type=Path,required=True);ap.add_argument('--receipt',type=Path,required=True);a=ap.parse_args();run=a.run.resolve();src=a.source.resolve();receipt=a.receipt.resolve();need(not src.exists()and not receipt.exists(),'fresh source/receipt');plan=strict(B/'SOURCE_PLAN_V1.json');native=strict(run/'RECEIPT.json')
 need(native['status']=='PASS_UNPAIRED300_CPP_BUILD_LINK_OUTPUT_ASSOCIATION_ONLY'and native['source_plan_sha256']==sha(B/'SOURCE_PLAN_V1.json'),'actual selected source-run association');need(len(native['records'])==1 and native['records'][0]['name']=='unpaired300','one exact actualprogram');r=native['records'][0]
 need(sha(B/plan['entry'])==plan['entry_sha256']==r['entry_source_sha256']and sha(B/plan['translation_unit'])==plan['translation_unit_sha256']==r['source_sha256'],'same exact actualsource');raw=run/'unpaired300/run.stdout';data=raw.read_bytes();need(len(data)==98432 and sha(raw)==r['output_sha256'],'exact full actualnativeoutput');tail=data[-128:];lo=int.from_bytes(tail[:64],'little');hi=int.from_bytes(tail[64:],'little');need(str(lo)==r['physical_total_low']and str(hi)==r['physical_total_high'],'actualfooter interpretation')
 text='''/- The actual native footer is a data proposal, never a numerical premise.
The exact source-algorithm total and its emitted bytes must be kernel-proved equal. -/
import SynergyVectorC300.FamilyAPI
import SynergyHeightC.EmitUBuffer
namespace SynergyVectorC300.ObservedOutput
open ScopedNumerical SynergyHeightC
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 100000
'''
 text+=f'def total : ProofBox := ⟨{lo},{hi}⟩\n';text+='def bytes : List Nat := ['+','.join(map(str,tail))+']\n'
 text+='''theorem total_exact : FamilyAPI.total 768=total := by decide +kernel

theorem bytes_exact : bytes=EmitUBuffer.bytes total.lo++EmitUBuffer.bytes total.hi := by
 decide +kernel

theorem encoding_exact : EmitUBuffer.bytes total.lo++EmitUBuffer.bytes total.hi=bytes :=
 bytes_exact.symm

theorem source_bytes : bytes=EmitUBuffer.bytes (FamilyAPI.total 768).lo++
 EmitUBuffer.bytes (FamilyAPI.total 768).hi :=
 bytes_exact.trans (congrArg
  (fun box : ProofBox=>EmitUBuffer.bytes box.lo++EmitUBuffer.bytes box.hi) total_exact.symm)

#print axioms total_exact
#print axioms bytes_exact
#print axioms encoding_exact
#print axioms source_bytes
end SynergyVectorC300.ObservedOutput
'''
 src.parent.mkdir(parents=True,exist_ok=True);src.write_text(text);receipt.parent.mkdir(parents=True,exist_ok=True);receipt.write_text(json.dumps(dict(status='ACTUAL_NATIVE_FOOTER_PROPOSAL_REQUIRES_KERNEL_AND_SOURCE_EXECUTION_PROOFS',source_sha256=sha(src),source_plan_sha256=sha(B/'SOURCE_PLAN_V1.json'),native_receipt_sha256=sha(run/'RECEIPT.json'),generator_sha256=sha(Path(__file__)),raw_output_sha256=sha(raw),raw_bytes=len(data),footer_bytes=len(tail),footer_sha256=hashlib.sha256(tail).hexdigest(),total_low=str(lo),total_high=str(hi),actual_unit_sha256=r['source_sha256'],actual_entry_sha256=r['entry_source_sha256'],actual_binary_sha256=r['binary_sha256'],actual_object_sha256=r['object_sha256'],qualification='Literalwords/bytes are extracted only from actualsource-associated binary output. They are untrusted data until kernel total equality and formal complete execution/consumer proofs close. This preparation is not PV, not a numerical premise, and not an ANT proof.'),indent=2)+'\n')
if __name__=='__main__':main()
