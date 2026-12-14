import OriginalClosure.DupDecode

namespace RoundFifteen
open OriginalClosure.Dup FreshFP
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

/-- Partition the complete general-register DUP class, including all reserved
    sizes, all 32 register numbers and both Q widths. -/
theorem frozen_general (q : Bool) (imm d n : Fin 32) :
    FFTCore.decode (pack q (BitVec.ofFin imm) (BitVec.ofFin d) (BitVec.ofFin n)).toNat =
      (if q && imm.val==8 then some (.dup d.val n.val) else none) := by
  cases q <;> fin_cases imm <;> revert d n <;> decide +kernel

private def allowed (q : Bool) (imm : Fin 32) :=
  let k := sizeOf (BitVec.ofFin imm)
  decide (k≤3 ∧ (k≠3 ∨ q=true))

theorem allocated (q : Bool) (imm : Fin 32) :
    (geometry q (BitVec.ofFin imm)).isSome = allowed q imm := by
  simp only [geometry_eq]
  revert q imm
  decide +kernel

def geometries := [false,true].flatMap fun q => (List.finRange 32).map fun imm => (q,imm)

theorem sizes : (geometries.filter (fun i => allowed i.1 i.2)).length*1024=59392 ∧
    (geometries.filter (fun i => !(allowed i.1 i.2))).length*1024=6144 ∧
    (geometries.filter (fun i => allowed i.1 i.2 && !(i.1 && i.2.val==8))).length*1024=58368 ∧
    (geometries.filter (fun i => allowed i.1 i.2 && !(i.1 && (i.2.val==8 || i.2.val==24)))).length*1024=57344 := by
  decide +kernel

theorem alias_fields (d n : BitVec 5) :
    (pack true 8 d n ^^^ pack true 24 d n)=0x00100000 := by
  unfold pack; bv_decide

#print axioms frozen_general
#print axioms sizes
end RoundFifteen
