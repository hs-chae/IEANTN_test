/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.ButheRepair.v1.Conclusions
import IEANTN.Nodes.BKLNW.v5.Conclusions
import ThetaGlobal
import LeeActual
import AxlerPrimeIntervalActual
import LichtmanPomeranceActual
import FanAllRange
import FanCanonical
import FanPsiOnlyCanonical

/-! Exact canonical wrappers. No generated Challenge is imported. The graph's
named psi/table/source inputs are explicit theorem arguments, never axioms. -/
namespace ButheRepair.v1

theorem challenge_counterexample : counterexample := by
  simpa only [counterexample, show (195/100 : ℝ) = 39/20 by norm_num] using
    ExactFinite.source_counterexample
theorem challenge_finite_upper_195 : finite_upper_195 := fun _ => Finite.theta_upper_195
theorem challenge_finite_lower_005 : finite_lower_005 := fun _ => Finite.theta_lower_005
theorem challenge_optimum_bracket : optimum_bracket := ExactFinite.optimum_bracket
theorem challenge_finite_exact_optimum : finite_exact_optimum := Finite.exact_optimum
theorem challenge_finite_least_onset : finite_least_onset := Finite.least_onset

theorem challenge_global_upper_195 (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds) :
    global_upper_195 := fun _ => Global.corrected_195 finitePsi globalPsi table

theorem challenge_global_lower_005 (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) : global_lower_005 :=
  fun _ => Global.signed_lower finitePsi globalPsi

theorem challenge_global_exact_optimum (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) : global_exact_optimum :=
  Global.exact_optimum finitePsi globalPsi

theorem challenge_global_least_onset (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds) :
    global_least_onset := Global.least_onset finitePsi globalPsi table

theorem challenge_lee_finite_bridge (globalPsi : Buthe.v1.theorem_2_psi) :
    lee_finite_bridge := fun _ => LeeActual.finite_theta_bridge globalPsi

theorem challenge_axler_prime_interval (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds) :
    axler_prime_interval := fun _ =>
  AxlerPrimeInterval.actual_prime_in_interval finitePsi globalPsi table

theorem challenge_lp_weighted_block : lp_weighted_block :=
  LichtmanPomerance.Actual.source_weighted_2000_2100

theorem challenge_lp_sigma1_half_block : lp_sigma1_half_block :=
  LichtmanPomerance.Actual.source_sigma1_half_2000_2100

theorem challenge_fan_equation23 (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (largeInput : BKLNW.v5.corollary_11_2_k2) :
    fan_equation23 := by
  intro q r hq hr hlo hqr hpow
  exact FanPomerance.Final.all_range_equation23 finitePsi globalPsi largeInput hq hr hlo hqr hpow

theorem challenge_fan_rough_241 (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (largeInput : BKLNW.v5.corollary_11_2_k2)
    (base : FanPomeranceInputs.v1.base_c3) (large : FanPomeranceInputs.v1.large_u) :
    fan_rough_241 := fun _ _ => FanCanonical.rough_241 finitePsi globalPsi largeInput base large

theorem challenge_fan_epsilon_budget (globalPsi : Buthe.v1.theorem_2_psi)
    (largeInput : BKLNW.v5.corollary_11_2_k2) : fan_epsilon_budget :=
  FanPsiOnlyCanonical.uniform_budget globalPsi largeInput

theorem challenge_fan_rough_from_budget (budget : fan_epsilon_budget)
    (base : FanPomeranceInputs.v1.base_c3) (large : FanPomeranceInputs.v1.large_u) :
    fan_rough_from_budget := fun _ _ =>
  FanPsiOnlyCanonical.rough_from_budget budget base large

#print axioms challenge_counterexample
#print axioms challenge_finite_upper_195
#print axioms challenge_finite_lower_005
#print axioms challenge_optimum_bracket
#print axioms challenge_finite_exact_optimum
#print axioms challenge_finite_least_onset
#print axioms challenge_global_upper_195
#print axioms challenge_global_lower_005
#print axioms challenge_global_exact_optimum
#print axioms challenge_global_least_onset
#print axioms challenge_lee_finite_bridge
#print axioms challenge_axler_prime_interval
#print axioms challenge_lp_weighted_block
#print axioms challenge_lp_sigma1_half_block
#print axioms challenge_fan_equation23
#print axioms challenge_fan_rough_241
#print axioms challenge_fan_epsilon_budget
#print axioms challenge_fan_rough_from_budget
end ButheRepair.v1
