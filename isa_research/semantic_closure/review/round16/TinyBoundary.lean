import TinyTotal
import TinyFlags
import OriginalClosure.ValueAudit

namespace ExactTiny
open SemanticFP SemanticFP.Arm SemanticFP.UnpackSource
set_option exponentiation.threshold 4096
set_option maxRecDepth 65536

/-- The largest finite positive word and half its upward spacing have normal
    operands. Their exact sum equals the overflow midpoint excluded by the lane. -/
theorem excluded_boundary (fpsr : Nat) :
    Normal 0x7fefffffffffffff ∧ Normal 0x7c90000000000000 ∧
    sum 0x7fefffffffffffff 0x7c90000000000000=overflowMidpoint ∧
    lane 0x7fefffffffffffff 0x7c90000000000000 fpsr=none := by
  have a : Normal 0x7fefffffffffffff := by decide +kernel
  have b : Normal 0x7c90000000000000 := by decide +kernel
  have v := sum_units _ _ a b
  have n : units 0x7fefffffffffffff+units 0x7c90000000000000 =
      ((2:ℤ)^54-1)*2^2044 := by decide +kernel
  rw [n] at v
  have eq : sum 0x7fefffffffffffff 0x7c90000000000000=overflowMidpoint := by
    rw [v]; norm_num [overflowMidpoint,unit,pow2]
  refine ⟨a,b,eq,?_⟩
  cases ce : lane 0x7fefffffffffffff 0x7c90000000000000 fpsr with
  | none => rfl
  | some w =>
    have bad := (returns_iff a b fpsr).1 ⟨w,ce⟩
    rw [eq,abs_of_pos (by norm_num [overflowMidpoint,pow2])] at bad
    exact (lt_irrefl _ bad).elim

theorem scalar_returns_iff {raw d n m} (s : FreshFP.Strict.State)
    (decoded : OriginalClosure.Scalar.Raw.decode (some raw)=some (.add,d,n,m))
    (al : s.pc.toNat%4=0) (a : Normal s.v[n]!) (b : Normal s.v[m]!) :
    (∃ t, scalarStep raw s=some t) ↔ |sum s.v[n]! s.v[m]!|<overflowMidpoint := by
  constructor
  · rintro ⟨t,done⟩
    apply (returns_iff a b s.fpsr).1
    cases e : lane s.v[n]! s.v[m]! s.fpsr with
    | none => simp [scalarStep,decoded,scalarWith,al,e] at done
    | some z => exact ⟨z,rfl⟩
  · intro ok
    obtain ⟨⟨w,q⟩,e⟩ := (returns_iff a b s.fpsr).2 ok
    exact ⟨{s with pc:=s.pc+4,v:=s.v.set! d w,fpsr:=q},by simp [scalarStep,decoded,scalarWith,al,e]⟩

theorem vector_returns_iff {raw d n m} (s : FreshFP.FFTCore.S)
    (decoded : OriginalClosure.Vector.resolve .add raw=some (d,n,m,2))
    (al : s.pc.toNat%4=0) (a : Normal s.lo[n]!) (b : Normal s.lo[m]!)
    (c : Normal s.hi[n]!) (e : Normal s.hi[m]!) :
    (∃ t, vectorStep raw s=some t) ↔
      |sum s.lo[n]! s.lo[m]!|<overflowMidpoint ∧ |sum s.hi[n]! s.hi[m]!|<overflowMidpoint := by
  constructor
  · rintro ⟨t,done⟩
    cases lo : lane s.lo[n]! s.lo[m]! s.fpsr with
    | none => simp [vectorStep,decoded,fftWith,al,lo] at done
    | some z =>
      obtain ⟨w,q⟩ := z
      refine ⟨(returns_iff a b s.fpsr).1 ⟨_,lo⟩,?_⟩
      apply (returns_iff c e q).1
      cases hi : lane s.hi[n]! s.hi[m]! q with
      | none => simp [vectorStep,decoded,fftWith,al,lo,hi] at done
      | some z => exact ⟨z,rfl⟩
  · rintro ⟨lower,upper⟩
    obtain ⟨⟨x,q⟩,lo⟩ := (returns_iff a b s.fpsr).2 lower
    obtain ⟨⟨y,r⟩,hi⟩ := (returns_iff c e q).2 upper
    exact ⟨_,vector_new s decoded al lo hi⟩

end ExactTiny

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let check (root : Name) (need : List Name) := do
    OriginalClosure.ValueAudit.requirePaths root need []
    let axioms ← Lean.collectAxioms root
    unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axioms}"
    logInfo m!"AXIOMS {root} {axioms}"
  check `ExactTiny.opposite_nearest [`ExactTiny.accepted,`ExactTiny.returned_value,`ExactTiny.magnitude_opposite,
    `SemanticFP.word_accurate,`SemanticFP.rounded_word_value,`SemanticFP.magnitude_characterization,
    `SemanticFP.Arm.binary_source_agrees]
  check `ExactTiny.returns_iff [`ExactTiny.returned_nearest,`ExactTiny.old_iff_range,`ExactTiny.magnitude_bounds]
  check `ExactTiny.excluded_boundary [`ExactTiny.returns_iff,`ExactTiny.sum_units]
  check `ExactTiny.scalar_returns_iff [`ExactTiny.returns_iff,`OriginalClosure.Scalar.Raw.decode]
  check `ExactTiny.vector_returns_iff [`ExactTiny.returns_iff,`OriginalClosure.Vector.resolve,`ExactTiny.vector_new]
  check `ExactTiny.exact_ufe [`SemanticFP.RoundSource.source_parses,`SemanticFP.StatusSource.process_eq,`SemanticFP.RegisterSource.a64_eq]
  check `ExactTiny.inexact_status [`SemanticFP.RoundSource.source_parses,`SemanticFP.RegisterSource.a64_eq]
