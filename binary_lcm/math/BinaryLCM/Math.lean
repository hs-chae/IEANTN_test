/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import E1Tertiary.LcmSurplus

namespace BinaryLCM

/-- Check the word decoded from an output slot by trial division through its square root. -/
def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : Nat.Prime p := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdiv
  exact ((h.2 d (by omega)).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdiv)

/-- Starting at the previous endpoint, check each strict edge and finally the tail. -/
def check (a b : ℕ) : List ℕ → Bool
  | [] => decide (b ≤ a)
  | p :: ps =>
    primeTest p && decide (a < p ∧ 125 * p < 126 * a) && check p b ps

/-- Each witnessing prime belongs to the list supplied to the consumer. -/
theorem covered_of_returned (ps : List ℕ) {a b : ℕ} (hc : check a b ps = true)
    {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x < b) :
    ∃ p ∈ ps, Nat.Prime p ∧ x < p ∧ (p : ℝ) < x + x / 125 := by
  induction ps generalizing a with
  | nil =>
    have hba : b ≤ a := by simpa [check] using hc
    have : (b : ℝ) ≤ a := by exact_mod_cast hba
    linarith
  | cons p ps ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hp : x < (p : ℝ)
    · refine ⟨p, List.mem_cons_self, primeTest_sound hc.1.1, hp, ?_⟩
      have hedge : (125 : ℝ) * p < 126 * a := by exact_mod_cast hc.1.2.2
      linarith
    · obtain ⟨q, hq, hrest⟩ := ih hc.2 (le_of_not_gt hp)
      exact ⟨q, List.mem_cons_of_mem p hq, hrest⟩

/-- The full real-variable finite interface, including both strict prime inequalities. -/
abbrev FiniteCover : Prop :=
  ∀ {x : ℝ}, 3273 ≤ x → x < 89693 →
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ (p : ℝ) < x + x / 125

theorem finite_of_checked {ps : List ℕ} (hc : check 3273 89693 ps = true) : FiniteCover := by
  intro x ha hb
  obtain ⟨p, _, h⟩ := covered_of_returned ps hc ha hb
  exact ⟨p, h⟩

/-- Historical split at the Dusart cutoff. The finite premise supplies every lower case. -/
theorem gap_of_finite (finite : FiniteCover) (hd : Dusart2018.v1.proposition_5_4) :
    E1Tertiary.LcmConstant.StrictGap 3273 := by
  intro x hx
  by_cases ht : x < 89693
  · exact finite hx ht
  · exact E1Tertiary.LcmTail.gap hd x (le_of_not_gt ht)

/-- The specialization and conclusion of E1Tertiary.LcmFinal.quantitative. -/
theorem quantitative_of_finite (finite : FiniteCover) (hd : Dusart2018.v1.proposition_5_4)
    (n : ℕ) (hn : 10712529 ≤ n) :
    ∃ m : ℕ, m < Nat.lcmUpto n ∧
      (1 + 1 / (10 * (n : ℝ))) * (ArithmeticFunction.sigma 1 (Nat.lcmUpto n) : ℝ)
        < ArithmeticFunction.sigma 1 m := by
  have he5 : Real.exp (5 : ℝ) < 3273 := by
    have he : Real.exp 1 ≤ (68 / 25 : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc Real.exp (5 : ℝ) = (Real.exp 1)^5 := by rw [Real.exp_one_pow]; norm_num
      _ ≤ (68 / 25 : ℝ)^5 := pow_le_pow_left₀ (Real.exp_pos 1).le he 5
      _ < 3273 := by norm_num
  have hlog : (5 : ℝ) ≤ Real.log 3273 := by
    simpa only [Real.log_exp] using (Real.log_lt_log (Real.exp_pos (5 : ℝ)) he5).le
  have hnn : (3273 : ℝ)^2 ≤ n := by exact_mod_cast hn
  exact E1Tertiary.LcmSurplus.quantitative_of_gap (gap_of_finite finite hd)
    (by norm_num : (5 : ℝ) ≤ 5) hlog n hnn

end BinaryLCM
