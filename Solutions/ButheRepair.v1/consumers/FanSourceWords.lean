/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import ButheThetaMath
import ButheThetaVerified

/-! Every source-executed prefix is reusable, not only the originally selected endpoints. -/
namespace ButheRepair.FanPomerance.SourceWords
open ButheRepair.ThetaPV ButheRepair.ThetaPV.Model ButheRepair.ThetaPV.Execution
open RHFrontier.FinitePsiPV.Model

 theorem chunk_prefix_exists {k len f n : Nat} {input output : Nat × Nat}
    (hk : k ≤ len) (run : chunk len f n input = some output) :
    ∃ mid, chunk k f n input = some mid := by
  induction k generalizing len f n input with
  | zero => exact ⟨input, rfl⟩
  | succ k ih =>
    cases len with
    | zero => omega
    | succ len =>
      cases f with
      | zero => simp [chunk] at run
      | succ f =>
        simp only [chunk] at run
        split at run
        next good =>
          obtain ⟨mid, hm⟩ := ih (by omega) run
          exact ⟨mid, by simpa only [chunk, good, ite_true] using hm⟩
        next => contradiction

 theorem every_source_prefix {n : Nat} (hn : 1 ≤ n) (hN : n ≤ 12000) :
    Verified.SourcePrefixState n (ledger n) := by
  obtain ⟨st, hs⟩ := chunk_prefix_exists (k := n-1)
    (by omega : n-1 ≤ 11999) Verified.run12000
  have hcheck := (chunk_spec hs).1
  have initial : ledger (2-1) = (0,0) := rfl
  have checked : checkBlock (n-1) 2 (ledger (2-1)) = some st := by
    simpa only [initial] using hcheck
  have heq := (checkBlock_spec (n-1) 2 (by omega) checked).1
  have index : 2 + (n-1) - 1 = n := by omega
  rw [index] at heq
  subst st
  exact ⟨actual_source_syntax, hs, rfl⟩

/-- `word` is the difference between two consecutive actual modeled C prefix states. -/
def SourceLogWord (p word : Nat) : Prop :=
  Verified.SourcePrefixState (p-1) (ledger (p-1)) ∧
    Verified.SourcePrefixState p (ledger p) ∧
      word = (ledger p).1 - (ledger (p-1)).1

 theorem source_log_word {p : Nat} (hp : p.Prime) (hP : p ≤ 12000) :
    SourceLogWord p (logLower p) := by
  have hp2 := hp.two_le
  have same := (primePowerBase_eq_self_iff_prime p hp2).mpr hp
  refine ⟨every_source_prefix (by omega) (by omega), every_source_prefix (by omega) hP, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  simp [ledger, addEntry, same]

 theorem source_log_bounds {p word : Nat} (hp : p.Prime) (hP : p ≤ 12000)
    (source_word : SourceLogWord p word) :
    (word : ℝ) ≤ 1000000000 * Real.log p ∧
      1000000000 * Real.log p ≤ (word : ℝ) + 896 := by
  have hword : word = logLower p :=
    source_word.2.2.trans (source_log_word hp hP).2.2.symm
  rw [hword]
  have h := RHFrontier.FinitePsiPV.LogBounds.logLower_spec p hp.two_le (by omega)
  constructor <;> linarith [h.1, h.2]

end ButheRepair.FanPomerance.SourceWords
