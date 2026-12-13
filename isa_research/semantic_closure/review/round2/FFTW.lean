import OriginalClosure.FFTMask
import SemanticFP.FFTError
import ISAConsumer.Audit
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace RoundTwo
open FreshFP.FFTCore OriginalClosure.FFTMask

/-- This is the decoded caller branch four words after the AND, not HI. -/
theorem actualCondition : decode 0x5400006d = some (.jump (some 13) false 12) :=
  by decide +kernel

theorem boundaryCases :
    FreshFP.FFTCore.cond 13 (cmpFlags (clear 0xfff0000000000000) maxFinite) = some false ∧
    FreshFP.FFTCore.cond 8 (cmpFlags (clear 0xfff0000000000000) maxFinite) = some true ∧
    FreshFP.FFTCore.cond 13 (cmpFlags (clear 0xffefffffffffffff) maxFinite) = some true ∧
    FreshFP.FFTCore.cond 13 (cmpFlags (clear 0xfff8000000000001) maxFinite) = some false ∧
    FreshFP.FFTCore.cond 13 (cmpFlags (clear 0x8000000000000001) maxFinite) = some true := by decide +kernel

/-- On sign-cleared input the actual signed comparison recognizes finiteness
for every 64-bit payload. This arithmetic result does not assert reachability. -/
theorem signedFinite (x : UInt64) :
    FreshFP.FFTCore.cond 13 (cmpFlags (clear x) maxFinite) =
      some (decide (x.toNat / 2^52 % 2048 ≠ 2047)) := by
  have hi : (clear x).toNat < 2^63 := by rw [clear_toNat]; exact Nat.mod_lt _ (by decide)
  have limit : maxFinite.toNat = 9218868437227405311 := rfl
  have less : (clear x - maxFinite).toNat ≥ 2^63 ↔ (clear x).toNat < maxFinite.toNat := by
    rw [UInt64.toNat_sub,limit]
    omega
  have zero : (clear x - maxFinite == 0) = decide ((clear x).toNat = maxFinite.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    rw [←UInt64.toNat_inj,UInt64.toNat_sub,limit]
    change ((_ % 2^64) = 0 ↔ _)
    omega
  have pack (n z c : Prop) [Decidable n] [Decidable z] [Decidable c] :
      FreshFP.FFTCore.cond 13 (((if n then 8 else 0) + (if z then 4 else 0) + (if c then 2 else 0)) + 0)
        = some (decide (z ∨ n)) := by
    by_cases hn : n <;> by_cases hz : z <;> by_cases hc : c <;>
      simp only [hn,hz,hc,↓reduceIte] <;> rfl
  dsimp only [cmpFlags]
  have pos : ¬ (maxFinite.toNat ≥ 2^63) := by decide
  simp only [Nat.not_le_of_lt hi, pos, decide_false, bne_self_eq_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, zero, decide_eq_true_eq]
  rw [pack]
  congr 2
  apply propext
  rw [←finite_iff,less]
  omega

open Lean Elab Command
run_cmd liftTermElabM do
  for root in [`RoundTwo.signedFinite,`RoundTwo.actualCondition,`RoundTwo.boundaryCases,
      `OriginalClosure.FFTMask.two_ticks] do
    let ax ← collectAxioms root
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms {root}: {ax}"
    logInfo m!"{root}: {(← getConstInfo root).type}\nAXIOMS {ax}"
  ISAConsumer.Audit.requirePaths `SemanticFP.FFTError.vectorPolynomial
    [`SemanticFP.FFT.vectorBody,`SemanticFPInput.raw_parses,`FFTWPoly.ExactEndpoint.all17_enclosed]
    [`OriginalClosure.FFTMask.native_action,`OriginalClosure.FFTMask.own_step,
     `OriginalClosure.FFTMask.two_ticks]
end RoundTwo
