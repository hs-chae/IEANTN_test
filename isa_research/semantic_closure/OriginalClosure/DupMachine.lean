import OriginalClosure.DupExecute
import OriginalClosure.ScalarRawApplications

namespace OriginalClosure.Dup
open FreshFP SemanticFP

inductive Outcome (words : Nat) where
  | undefined
  | access (target : Fin 4)
  | write (d : Fin 32) (dst : Fin words → UInt64) (status : Nat)

def execute {words : Nat} (spec : Scalar.Setup) (w : BitVec 32) (x : Nat → UInt64)
    (z : Nat → Fin words → UInt64) (initial : BitVec 128) (status : Nat) : Option (Outcome words) := do
  let (q,imm,d,n) ← fields w
  let some (width,data,_) := geometry q imm | return .undefined
  if let some target := Scalar.trapTarget spec.controls then return .access target
  let element ← xread x n.val width
  let result ← fill data width element initial
  let payload := if data=128 then result else ((result.extractLsb' 0 64).setWidth 128)
  return .write d (Vector.writeZ (z d.val) payload spec.sve spec.zeroUpper spec.vl) status

theorem double_result {words} (spec : Scalar.Setup) (imm d n : BitVec 5) (mode : imm.toNat=8 ∨ imm.toNat=24)
    (x : Nat → UInt64) (z : Nat → Fin words → UInt64) (initial : BitVec 128) (status : Nat) :
    execute spec (pack true imm d n) x z initial status =
      match Scalar.expectedTarget spec.controls with
      | some el => some (.access el)
      | none =>
        let value := if n.toNat=31 then 0 else x n.toNat
        some (.write d.toFin (Vector.writeZ (z d.toNat) (Vector.packed value value) spec.sve spec.zeroUpper spec.vl) status) := by
  have geometry' := (two_lanes true imm).mpr ⟨rfl,mode⟩
  have hx : xread x n.toNat 64=some (if n.toNat=31 then 0 else x n.toNat) := x64 x n.toFin
  cases tgt : Scalar.expectedTarget spec.controls <;>
    simp [execute,packed_fields,geometry',Scalar.trap_classification,tgt,hx,filled_double]

/-- Select this form from the raw diagram. The operation itself executes the original
    loop for both the canonical and the ignored-bit encoding. -/
def accepts (w : BitVec 32) : Bool := w &&& 0xbfe0fc00#32 == 0x0e000c00#32

def physical_step (raw : Option (BitVec 32)) (choice : Bool) (seed : BitVec 128)
    (s : FFTCore.S) : Option FFTCore.S := do
  let w ← raw
  guard (s.pc.toNat%4=0)
  let .write d result status ← execute (Scalar.profile choice) w (fun i => s.x[i]!)
    (fun i (j : Fin 2) => if j=0 then s.lo[i]! else s.hi[i]!) seed s.fpsr | none
  return {FFTCore.vw {s with pc := s.pc+4} d.val (result 0) (result 1) with fpsr := status}

theorem same_action (choice : Bool) (seed : BitVec 128) (s : FFTCore.S) (imm d n : BitVec 5)
    (mode : imm.toNat=8 ∨ imm.toNat=24) :
    physical_step (some (pack true imm d n)) choice seed s =
      (if s.pc.toNat%4=0 then some (FFTCore.vw {s with pc := s.pc+4} d.toNat
        (FFTCore.xr s n.toNat) (FFTCore.xr s n.toNat)) else none) := by
  by_cases aligned : s.pc.toNat%4=0 <;> cases choice <;>
    simp [physical_step,aligned,double_result _ _ _ _ mode,Scalar.profile,Scalar.el0_open,Vector.vector_write,FFTCore.xr,FFTCore.vw]

theorem old_alias_failure (d n : Fin 32) :
    FFTCore.decode (pack true 24 (.ofFin d) (.ofFin n)).toNat=none ∧
    ∀ choice seed s, physical_step (some (pack true 24 (.ofFin d) (.ofFin n))) choice seed s=
      physical_step (some (pack true 8 (.ofFin d) (.ofFin n))) choice seed s := by
  refine ⟨(old_partition d n).2,?_⟩
  intro choice seed s
  rw [same_action _ _ _ _ _ _ (Or.inr rfl),same_action _ _ _ _ _ _ (Or.inl rfl)]

end OriginalClosure.Dup
