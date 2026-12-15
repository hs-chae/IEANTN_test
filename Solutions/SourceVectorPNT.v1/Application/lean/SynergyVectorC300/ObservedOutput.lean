/- The actual native footer is a data proposal, never a numerical premise.
The exact source-algorithm total and its emitted bytes must be kernel-proved equal. -/
import SynergyVectorC300.FamilyAPI
import SynergyHeightC.EmitUBuffer
namespace SynergyVectorC300.ObservedOutput
open ScopedNumerical SynergyHeightC
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 100000
def total : ProofBox := ⟨2968714888431029502181009537276862175,2968714888431029502237649054467240102⟩
def bytes : List Nat := [223,94,144,215,136,233,64,1,21,172,227,211,241,192,59,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,166,48,242,21,224,34,10,2,21,172,227,211,241,192,59,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem total_exact : FamilyAPI.total 768=total := by decide +kernel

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
