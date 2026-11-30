/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FanPhiIterationBudget
import PsiOnlyTheta

/-! Additive Fan propagation using the original global psi band alone for the
bounded theta input. No eq(6.2), Table1, or false theta premise is used. Original
base and large-u counting inputs remain explicitly separate. The small weighted
calculation is kernel postprocessing of source-linked C words, not a new C run. -/
namespace ButheRepair.FanPomerance.PsiOnlyFinal
open ButheRepair.FanPomerance.Finite Abel RealCounts

theorem all_range_epsilon (globalPsi : Buthe.v1.theorem_2_psi) (largeInput : Abel.BKLNWCor11_2)
    {q r : Nat} (hq : q.Prime) (hr : r.Prime) (hqlo : 241 ≤ q)
    (hqr : q ≤ r) (hpow : r^3 ≤ q^4) :
    epsilonAt q r * Real.log q ≤ (1/103 : ℝ) := by
  by_cases small : q < 1000
  · exact Actual.small_epsilon hq hr hqlo small hqr
      (admissible_real_endpoint_iff.mpr hpow)
  · have hq1000 : 1000 < q := by
      have hnot : ¬Nat.Prime 1000 := by norm_num
      have hne : q ≠ 1000 := fun eq => hnot (eq ▸ hq)
      omega
    by_cases bounded : r ≤ 10000000000000000000
    · have hrR : (r : ℝ) ≤ (10 : ℝ)^19 := by norm_num; exact_mod_cast bounded
      have hqrR : (q : ℝ) ≤ r := by exact_mod_cast hqr
      have hqR : (q : ℝ) ≤ (10 : ℝ)^19 := hqrR.trans hrR
      have left := ButheRepair.PsiOnly.prime_left_strict_21 globalPsi hq hq1000 hqR
      have hqR1000 : (1000 : ℝ) ≤ q := by exact_mod_cast hq1000.le
      have upper : ∀ t ∈ Set.Icc (q : ℝ) r, Chebyshev.theta t ≤ t := by
        intro t ht
        exact ButheRepair.PsiOnly.theta_le_self globalPsi (by linarith [ht.1]) (ht.2.trans hrR)
      have he := epsilon_from_theta_upper hq hqr upper
      have envelope := epsilon_from_deficit hqR1000 left.le he
      have hf := factor_from_envelope hqR1000 envelope
      unfold factorCap at hf
      linarith
    · exact Final.large_epsilon_factor largeInput hq
        (Abel.large_endpoint_forces_q (by omega) hpow).le hqr


theorem uniform_budget (globalPsi : Buthe.v1.theorem_2_psi)
    (largeInput : Abel.BKLNWCor11_2) : IterationBudget.UniformEpsilonBudget := by
  intro q r hq hr hqlo hqr hpow
  exact all_range_epsilon globalPsi largeInput hq hr hqlo hqr hpow

theorem all_range_equation23 (globalPsi : Buthe.v1.theorem_2_psi)
    (largeInput : Abel.BKLNWCor11_2) {q r : Nat} (hq : q.Prime) (hr : r.Prime)
    (hqlo : 241 ≤ q) (hqr : q ≤ r) (hpow : r^3 ≤ q^4) :
    baseCoefficient * (1+epsilonAt q r*Real.log q)^5 < finalCoefficient := by
  apply equation_23_from_factor (epsilon_factor_nonneg hq hr)
  have h := all_range_epsilon globalPsi largeInput hq hr hqlo hqr hpow
  unfold factorCap
  linarith only [h]

theorem after_steps (globalPsi : Buthe.v1.theorem_2_psi)
    (largeInput : Abel.BKLNWCor11_2) (base : OpenBound 3 baseCoefficient) (j : Nat) :
    OpenBound (3+j) (baseCoefficient*factorCap^j) :=
  IterationBudget.after_steps (uniform_budget globalPsi largeInput) base j

theorem original_iteration_conclusion (globalPsi : Buthe.v1.theorem_2_psi)
    (largeInput : Abel.BKLNWCor11_2) (base : OpenBound 3 baseCoefficient)
    (largeU : Iteration.LargeUInput) {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) :
    (Phi x y : ℝ) < finalCoefficient*x/Real.log y :=
  IterationBudget.original_iteration_conclusion (uniform_budget globalPsi largeInput)
    base largeU hy h2

theorem phi_le_exact_budget (globalPsi : Buthe.v1.theorem_2_psi)
    (largeInput : Abel.BKLNWCor11_2) (base : OpenBound 3 baseCoefficient)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) (h8 : x < y^8) :
    (Phi x y : ℝ) ≤ (21733603081216/36227314821875 : ℝ)*x/Real.log y :=
  IterationBudget.phi_le_exact_budget (uniform_budget globalPsi largeInput) base hy h2 h8

theorem phi_lt_decimal (globalPsi : Buthe.v1.theorem_2_psi)
    (largeInput : Abel.BKLNWCor11_2) (base : OpenBound 3 baseCoefficient)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) (h8 : x < y^8) :
    (Phi x y : ℝ) < (0.599924 : ℝ)*x/Real.log y :=
  IterationBudget.phi_lt_decimal (uniform_budget globalPsi largeInput) base hy h2 h8

end ButheRepair.FanPomerance.PsiOnlyFinal
