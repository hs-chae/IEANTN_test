/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheAnalyticTransfer
import ButhePrimeLeft
import A04SignedTheta
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions

/-! Repaired high-range bridge. Named published psi/table inputs remain hypotheses;
the historically refuted theta node is never assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace ButheRepair.Analytic

theorem finite_band_of_source (h : ButheNumerics.v1.eq_6_2) : FinitePsiBand := by
  intro x hx hX
  have hx0 : 0 < x := by linarith only [hx]
  have hs := sqrt_pos.mpr hx0
  obtain ⟨lo, hi⟩ := h x hx hX
  constructor
  · have hl := (le_div_iff₀ hs).mp lo
    norm_num at hl ⊢
    exact hl
  · have hu := (div_le_iff₀ hs).mp hi
    norm_num at hu ⊢
    exact hu

theorem global_band_of_source (h : Buthe.v1.theorem_2_psi) : GlobalPsiBand := by
  intro x hx hX
  have hp := h x hx hX
  norm_num at hp ⊢
  exact hp

/-- The old refuted all-real theta assertion is not an input. -/
theorem highrange_caps (finite : ButheNumerics.v1.eq_6_2)
    (global : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : (10 : ℝ)^7 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    (2433 / 40000 : ℝ) * sqrt x ≤ x - Chebyshev.theta x ∧
      x - Chebyshev.theta x ≤ (388157 / 200000 : ℝ) * sqrt x := by
  have hs := sqrt_nonneg x
  by_cases early : x ≤ (10 : ℝ)^10
  · obtain ⟨lo, hi⟩ := finite_analytic_caps (finite_band_of_source finite)
      (global_band_of_source global) hx (early.trans (by norm_num))
    constructor <;> linarith only [lo, hi, hs]
  · have hData : SignedTheta.table1 = Buthe.v1.table_1 := by
      norm_num [SignedTheta.table1, Buthe.v1.table_1]
    have hT : SignedTheta.Table1 := by
      simpa only [SignedTheta.Table1, Buthe.v1.table_1_interval_bounds, hData] using table
    have hP : SignedTheta.ButhePsi := global
    have cap := SignedTheta.cap_global hP hT (le_of_lt (lt_of_not_ge early)) hX
    norm_num at cap ⊢
    exact cap

/-- Finite data required by the repaired global upper bound, with deliberate endpoints. -/
def FiniteThetaUpper (a c : ℝ) : Prop :=
  ∀ x : ℝ, a ≤ x → x ≤ (10 : ℝ)^7 → x - Chebyshev.theta x ≤ c * sqrt x

theorem corrected_upper {a c : ℝ} (finiteTheta : FiniteThetaUpper a c)
    (hc : (388157 / 200000 : ℝ) ≤ c) (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : a ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    x - Chebyshev.theta x ≤ c * sqrt x := by
  by_cases early : x ≤ (10 : ℝ)^7
  · exact finiteTheta x hx early
  · have upper := (highrange_caps finitePsi globalPsi table
      (le_of_lt (lt_of_not_ge early)) hX).2
    exact upper.trans (mul_le_mul_of_nonneg_right hc (sqrt_nonneg x))

theorem corrected_195 (finiteTheta : FiniteThetaUpper 1427 (39 / 20))
    (finitePsi : ButheNumerics.v1.eq_6_2) (globalPsi : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds) {x : ℝ}
    (hx : 1427 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    x - Chebyshev.theta x ≤ (39 / 20 : ℝ) * sqrt x := by
  exact corrected_upper finiteTheta (by norm_num) finitePsi globalPsi table hx hX

theorem highrange_prime_left (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds)
    {q : ℕ} (hq : Nat.Prime q) (hlo : (10 : ℝ)^7 ≤ (q : ℝ))
    (hhi : (q : ℝ) ≤ (10 : ℝ)^19) :
    (q : ℝ) - IEANTN.primeThetaLeft q < (21 / 10 : ℝ) * sqrt (q : ℝ) := by
  exact prime_left_of_right hq hlo (highrange_caps finitePsi globalPsi table hlo hhi).2

def FinitePrimeLeftBand : Prop :=
  ∀ q : ℕ, Nat.Prime q → 1000 < q → (q : ℝ) ≤ (10 : ℝ)^7 →
    (q : ℝ) - IEANTN.primeThetaLeft q < (21 / 10 : ℝ) * sqrt (q : ℝ)

/-- This is the exact full prime-left contract consumed by the repaired sieve iteration.
Its finite provider is to be proved by the separately source-verified finite program. -/
theorem full_prime_left (finiteLeft : FinitePrimeLeftBand)
    (finitePsi : ButheNumerics.v1.eq_6_2) (globalPsi : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds) {q : ℕ} (hq : Nat.Prime q)
    (hlo : 1000 < q) (hhi : (q : ℝ) < (10 : ℝ)^19) :
    (q : ℝ) - IEANTN.primeThetaLeft q < (21 / 10 : ℝ) * sqrt (q : ℝ) := by
  by_cases early : (q : ℝ) ≤ (10 : ℝ)^7
  · exact finiteLeft q hq hlo early
  · exact highrange_prime_left finitePsi globalPsi table hq
      (le_of_lt (lt_of_not_ge early)) hhi.le

#print axioms highrange_prime_left
#print axioms full_prime_left
#print axioms highrange_caps
#print axioms corrected_upper
#print axioms corrected_195
end ButheRepair.Analytic
