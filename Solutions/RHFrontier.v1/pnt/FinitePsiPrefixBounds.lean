/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PrimePowerBaseCorrect
import FinitePsiCheckModel
import Mathlib.Tactic

/-! Generic real correctness of the actual source model's streamed prefix.
The logarithm implementation's proved interval specification is an explicit
input here; finite execution and source correspondence remain separate. -/
namespace RHFrontier.PNT

open Real RHFrontier.FinitePsiPV.Model RHFrontier.FinitePsiPV.CheckModel

theorem primePowerBase_bounds {n : ℕ} (positive : 0 < primePowerBase n) :
    2 ≤ primePowerBase n ∧ primePowerBase n ≤ n := by
  have hn : 2 ≤ n := by
    by_contra small
    have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl <;> simp [primePowerBase] at positive
  by_cases power : IsPrimePow n
  · rw [primePowerBase_correct n hn, if_pos power]
    exact ⟨(Nat.minFac_prime (by omega)).two_le, Nat.minFac_le (by omega)⟩
  · simp only [primePowerBase_correct n hn, power, ↓reduceIte, lt_self_iff_false] at positive

#print axioms primePowerBase_bounds

theorem psi_nat_succ (n : ℕ) :
    Chebyshev.psi (n + 1 : ℕ) = Chebyshev.psi n + Real.log (primePowerBase (n + 1)) := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  simp only [Nat.floor_natCast]
  simpa only [log_primePowerBase_eq_vonMangoldt] using
    Finset.sum_Icc_succ_top (by omega : 0 ≤ n + 1) ArithmeticFunction.vonMangoldt

#print axioms psi_nat_succ

theorem prefix_real_enclosure {B : ℕ}
    (log_spec : ∀ p : ℕ, 2 ≤ p → p ≤ B →
      (logLower p : ℝ) / 1000000000 ≤ Real.log p ∧
        Real.log p ≤ ((logLower p : ℝ) + 896) / 1000000000)
    (n : ℕ) (hn : n ≤ B) :
    (lower n : ℝ) / 1000000000 ≤ Chebyshev.psi n ∧
      Chebyshev.psi n ≤ (upper n : ℝ) / 1000000000 := by
  induction n with
  | zero => simp [lower, upper, prefixState, Chebyshev.psi]
  | succ n ih =>
    have old := ih (by omega : n ≤ B)
    have recurrence := psi_nat_succ n
    by_cases positive : 0 < primePowerBase (n + 1)
    · obtain ⟨base2, baseN⟩ := primePowerBase_bounds positive
      have logs := log_spec (primePowerBase (n + 1)) base2 (baseN.trans hn)
      rw [recurrence]
      simp only [lower, upper, prefixState, step, positive, ↓reduceIte,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at old ⊢
      constructor <;> linarith only [old.1, old.2, logs.1, logs.2]
    · have zero : primePowerBase (n + 1) = 0 := by omega
      simp only [zero, Nat.cast_zero, log_zero, add_zero] at recurrence
      rw [recurrence]
      simpa only [lower, upper, prefixState, step, positive, ↓reduceIte] using old

#print axioms prefix_real_enclosure

end RHFrontier.PNT
