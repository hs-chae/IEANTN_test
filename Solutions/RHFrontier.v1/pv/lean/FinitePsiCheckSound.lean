/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiCheckModel
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RHFrontier.FinitePsiPV.CheckModel

theorem checkLoop_true_prefix (fuel n : Nat) (hn : 0 < n)
    (h : checkLoop fuel n (prefixState (n - 1)) = true) :
    ∀ k, n ≤ k → k < n + fuel → cell k (prefixState k) = true := by
  induction fuel generalizing n with
  | zero => intro k hk hk'; omega
  | succ fuel ih =>
      have hp : step n (prefixState (n - 1)) = prefixState n := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, prefixState]
        congr 1
        omega
      simp only [checkLoop, hp, Bool.and_eq_true] at h
      intro k hk hk'
      by_cases hkn : k = n
      · subst k; exact h.1
      · apply ih (n + 1) (by omega) (by simpa using h.2) k <;> omega

theorem milli_ceiling_covers (d : Nat) :
    d ≤ 1000000 * ((d + 999999) / 1000000) := by
  have hmod := Nat.mod_lt (d + 999999) (by omega : 0 < 1000000)
  have heq := Nat.mod_add_div (d + 999999) 1000000
  omega

theorem cell_true_budget (n : Nat) (hn : 101 ≤ n)
    (h : cell n (prefixState n) = true) :
    upper n ≤ 1000000000 * n + 1000000 * leftMilli n ∧
      1000000000 * (n + 1) ≤ lower n + 1000000 * rightMilli n ∧
      (10 * leftMilli n)^2 ≤ 8033^2 * n ∧
      (10 * rightMilli n)^2 ≤ 8033^2 * (n + 1) := by
  simp only [cell, if_neg (by omega : ¬n < 101), Bool.and_eq_true,
    decide_eq_true_eq] at h
  have hl := milli_ceiling_covers (upper n - 1000000000 * n)
  have hr := milli_ceiling_covers (1000000000 * (n + 1) - lower n)
  change upper n - 1000000000 * n ≤ 1000000 * leftMilli n at hl
  change 1000000000 * (n + 1) - lower n ≤ 1000000 * rightMilli n at hr
  exact ⟨by omega, by omega, h.1.2, h.2⟩

#print axioms checkLoop_true_prefix
#print axioms cell_true_budget
end RHFrontier.FinitePsiPV.CheckModel
