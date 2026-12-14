import OriginalClosure.FPControlOperands
import OriginalClosure.FPCompareEffect
import OriginalClosure.FPSelectCondition
import OriginalClosure.ScalarExecute

namespace OriginalClosure.FPControl
open SemanticFP

inductive Effect (words : Nat) where
  | access (target : Fin 4)
  | compared (result : Comparison)
  | selected (reg : Nat) (value : Fin words → UInt64) (flags fpsr : Nat)

def run {words : Nat} (spec : Scalar.Setup) (form : Form) (w : BitVec 32)
    (z : Nat → Fin words → UInt64) (nonempty : 0<words) (flags fpsr : Nat) : Option (Effect words) := do
  let ins ← decode form w
  if let some target := Scalar.trapTarget spec.controls then return .access target
  let read := fun n => z n ⟨0,nonempty⟩
  match ins with
  | .cmp n m signal =>
    return .compared (compareEffect (read n) ((m.map read).getD (fpZero false)) signal spec.fpcr fpsr)
  | .select d n m cc =>
    let bits := if condition cc flags then read n else read m
    return .selected d (Scalar.writeZ (z d) bits spec.sve spec.zeroUpper spec.vl) flags fpsr

theorem access_first {words} (spec : Scalar.Setup) (form : Form) (w : BitVec 32)
    (z : Nat → Fin words → UInt64) (pos : 0<words) (flags fpsr : Nat) (ins : Decoded) (t : Fin 4)
    (yes : decode form w=some ins) (blocked : Scalar.expectedTarget spec.controls=some t) :
    run spec form w z pos flags fpsr=some (.access t) := by
  simp [run,yes,Scalar.trap_classification,blocked]

theorem reg_run {words} (spec : Scalar.Setup) (n m : BitVec 5) (z : Nat → Fin words → UInt64)
    (pos : 0<words) (flags fpsr : Nat) (ok : Scalar.expectedTarget spec.controls=none) :
    run spec .compareRegs (regWord n m) z pos flags fpsr =
      some (.compared (compareEffect (z n.toNat ⟨0,pos⟩) (z m.toNat ⟨0,pos⟩) true spec.fpcr fpsr)) := by
  simp [run,reg_decode,Scalar.trap_classification,ok]

theorem zero_run {words} (spec : Scalar.Setup) (n : BitVec 5) (z : Nat → Fin words → UInt64)
    (pos : 0<words) (flags fpsr : Nat) (ok : Scalar.expectedTarget spec.controls=none) :
    run spec .compareZero (zeroWord n) z pos flags fpsr =
      some (.compared (compareEffect (z n.toNat ⟨0,pos⟩) 0 true spec.fpcr fpsr)) := by
  simp [run,zero_decode,Scalar.trap_classification,ok,positive_zero]

theorem select_run {words} (spec : Scalar.Setup) (d n m : BitVec 5) (cc : BitVec 4)
    (z : Nat → Fin words → UInt64) (pos : 0<words) (flags fpsr : Nat)
    (ok : Scalar.expectedTarget spec.controls=none) :
    run spec .select (selWord d n m cc) z pos flags fpsr =
      some (.selected d.toNat (Scalar.writeZ (z d.toNat)
        (if Arm.condHolds cc.toNat flags then z n.toNat ⟨0,pos⟩ else z m.toNat ⟨0,pos⟩)
        spec.sve spec.zeroUpper spec.vl) flags fpsr) := by
  simp [run,select_decode,Scalar.trap_classification,ok,all_conditions]

/-- Choosing a register performs a bit copy even if its payload signals as a NaN when unpacked. -/
theorem chosen_low {words} (spec : Scalar.Setup) (d n m : BitVec 5) (cc : BitVec 4)
    (z : Nat → Fin words → UInt64) (pos : 0<words) (flags fpsr : Nat)
    (ok : Scalar.expectedTarget spec.controls=none) (vl : 2≤spec.vl) :
    ∃ dst, run spec .select (selWord d n m cc) z pos flags fpsr=some (.selected d.toNat dst flags fpsr) ∧
      dst ⟨0,pos⟩=(if Arm.condHolds cc.toNat flags then z n.toNat ⟨0,pos⟩ else z m.toNat ⟨0,pos⟩) ∧
      ∀ j, dst j=(if spec.zeroUpper || j.val < (if spec.sve then spec.vl else 2) then
                  (if j.val=0 then dst ⟨0,pos⟩ else 0) else z d.toNat j) := by
  rw [select_run spec d n m cc z pos flags fpsr ok]
  refine ⟨_,rfl,?_,?_⟩
  · simpa using Scalar.low128 (z d.toNat) _ spec.sve spec.zeroUpper spec.vl vl (⟨0,pos⟩ : Fin words) (by change 0 < 2; decide)
  · intro j
    rw [Scalar.low128 _ _ _ _ _ vl (⟨0,pos⟩ : Fin words) (by change 0 < 2; decide)]
    exact Scalar.writeZ_classification ..

end OriginalClosure.FPControl
