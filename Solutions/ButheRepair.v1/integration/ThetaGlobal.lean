/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ThetaFinite
import ThetaSignedTail
import ButheHighRange

/-! The finite source-first repair is joined to explicit published psi inputs.
These are conditional 10^19 results: the original high-range zero/table
computations have not been source-first reverified by this low-range project.
The exact optimum and signed lower bound require no Table1 hypothesis. -/
namespace ButheRepair.Global
open Real Coefficient

theorem corrected_195 (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : 1427 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    x-Chebyshev.theta x ≤ (39/20 : ℝ)*sqrt x :=
  Analytic.corrected_195 (fun _ => Finite.theta_upper_195)
    finitePsi globalPsi table hx hX

theorem signed_lower (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : 1000 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    (1/20 : ℝ)*sqrt x ≤ x-Chebyshev.theta x := by
  by_cases early : x ≤ (10 : ℝ)^7
  · exact Finite.theta_lower_005 hx early
  · exact Analytic.theta_lower_005_without_table (Analytic.finite_band_of_source finitePsi)
      (Analytic.global_band_of_source globalPsi) (le_of_not_ge early) hX

theorem theta_le_self (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : 1000 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    Chebyshev.theta x ≤ x := by
  have h := signed_lower finitePsi globalPsi hx hX
  linarith only [h,sqrt_nonneg x]

theorem strict_optimum (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : 1423 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    x-Chebyshev.theta x < leftObstruction1427*sqrt x := by
  by_cases early : x ≤ (10 : ℝ)^7
  · exact Finite.theta_strict_optimum hx early
  · have htail := (abs_le.mp (Analytic.theta_abs_196_without_table
      (Analytic.finite_band_of_source finitePsi) (Analytic.global_band_of_source globalPsi)
      (le_of_not_ge early) hX)).2
    have hp : 0 < sqrt x := sqrt_pos.mpr (by linarith only [hx])
    have hcoef : (49/25 : ℝ) < leftObstruction1427 := by
      linarith only [ExactFinite.optimum_bracket.1]
    exact htail.trans_lt (mul_lt_mul_of_pos_right hcoef hp)

theorem exact_optimum (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) :
    (∀ x : ℝ, 1423 ≤ x → x ≤ (10 : ℝ)^19 →
      x-Chebyshev.theta x < leftObstruction1427*sqrt x) ∧
    (∀ c : ℝ, (∀ x : ℝ, 1423 ≤ x → x ≤ (10 : ℝ)^19 →
      x-Chebyshev.theta x ≤ c*sqrt x) → leftObstruction1427 ≤ c) :=
  ⟨fun _ => strict_optimum finitePsi globalPsi,
    fun _ => ExactFinite.least_coefficient (by norm_num)⟩

theorem least_onset (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds) :
    (∀ x : ℝ, 1427 ≤ x → x ≤ (10 : ℝ)^19 →
      x-Chebyshev.theta x ≤ (39/20 : ℝ)*sqrt x) ∧
    (∀ a : ℝ, a < 1427 → ∃ x : ℝ, a ≤ x ∧ x ≤ (10 : ℝ)^19 ∧
      (39/20 : ℝ)*sqrt x < x-Chebyshev.theta x) := by
  refine ⟨fun _ => corrected_195 finitePsi globalPsi table, ?_⟩
  intro a ha
  obtain ⟨x,hax,hx,bad⟩ := Finite.least_onset.2 a ha
  exact ⟨x,hax,hx.trans (by norm_num),bad⟩

/-- Fan's prime-left input is recovered without Table1. The high-range
logarithm allowance is proved analytically and the finite provider is actual C. -/
theorem prime_left_strict_21 (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) {q : ℕ} (hq : Nat.Prime q)
    (hlo : 1000 < q) (hhi : (q : ℝ) ≤ (10 : ℝ)^19) :
    (q : ℝ)-IEANTN.primeThetaLeft q < (21/10 : ℝ)*sqrt q := by
  by_cases early : (q : ℝ) ≤ (10 : ℝ)^7
  · exact Finite.prime_left_strict_21 hq hlo early
  · have hq7 : (10 : ℝ)^7 ≤ (q : ℝ) := le_of_not_ge early
    have hi := (abs_le.mp (Analytic.theta_abs_196_without_table
      (Analytic.finite_band_of_source finitePsi) (Analytic.global_band_of_source globalPsi)
      hq7 hhi)).2
    have logBound := Analytic.log_le_sqrt_allowance hq7
    have hp : 0 < sqrt (q : ℝ) := sqrt_pos.mpr (by exact_mod_cast hq.pos)
    rw [← Analytic.thetaLeft, Analytic.prime_theta_left_eq_sub hq]
    linarith only [hi,logBound,hp]

#print axioms corrected_195
#print axioms signed_lower
#print axioms theta_le_self
#print axioms strict_optimum
#print axioms exact_optimum
#print axioms least_onset
#print axioms prime_left_strict_21
end ButheRepair.Global
