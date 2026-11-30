/-
Copyright (c) 2026 Hyunsik Chae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hyunsik Chae
-/
import FanFiniteActual
import FanScaledAbelTransfer
import ThetaGlobal

/-! Full range of the actual weighted-prime coefficient in Fan–Pomerance equation(23).
The finite source-first C layer and kernel weighted postprocessor are composed
with precisely named original published high-range inputs. No Table1 assumption
is needed. This coefficient theorem is separate from the original rough-number
base-regime and complete iteration-domain proof obligations. -/
namespace ButheRepair.FanPomerance.Final
open ButheRepair.FanPomerance.Finite
open Abel

 theorem all_range_equation23 (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (largeInput : Abel.BKLNWCor11_2)
    {q r : Nat} (hq : q.Prime) (hr : r.Prime) (hqlo : 241 ≤ q)
    (hqr : q ≤ r) (hpow : r^3 ≤ q^4) :
    baseCoefficient * (1 + epsilonAt q r * Real.log q)^5 < finalCoefficient := by
  by_cases small : q < 1000
  · exact Actual.small_equation23 hq hr hqlo small hqr
      (admissible_real_endpoint_iff.mpr hpow)
  · have hq1000 : 1000 < q := by
      have hnot : ¬Nat.Prime 1000 := by norm_num
      have hne : q ≠ 1000 := fun eq => hnot (eq ▸ hq)
      omega
    by_cases bounded : r ≤ 10000000000000000000
    · have hrR : (r : ℝ) ≤ (10 : ℝ)^19 := by norm_num; exact_mod_cast bounded
      have hqrR : (q : ℝ) ≤ r := by exact_mod_cast hqr
      have hqR : (q : ℝ) ≤ (10 : ℝ)^19 := hqrR.trans hrR
      have left := Global.prime_left_strict_21 finitePsi globalPsi hq hq1000 hqR
      have upper : ∀ t ∈ Set.Icc (q : ℝ) r, Chebyshev.theta t ≤ t := by
        intro t ht
        have hqR1000 : (1000 : ℝ) < q := by exact_mod_cast hq1000
        exact Global.theta_le_self finitePsi globalPsi (by linarith [ht.1]) (ht.2.trans hrR)
      exact Abel.high_equation23 hq hr hq1000.le hqr upper left.le
    · exact Abel.large_equation23 largeInput hq hr
        (Abel.large_endpoint_forces_q (by omega) hpow).le hqr


/-- A uniform factor budget, not just the final fifth-power comparison. -/
theorem large_epsilon_factor (source : Abel.BKLNWCor11_2) {q r : Nat}
    (hq : q.Prime) (hlarge : 100000000000000 ≤ q) (hqr : q ≤ r) :
    epsilonAt q r * Real.log q ≤ (1/103 : ℝ) := by
  have hlog := log_large_prime hlarge
  have hqR : (100000000000000 : ℝ) ≤ q := by exact_mod_cast hlarge
  have hlq : 0 < Real.log (q : ℝ) := by linarith
  have uniform : ∀ t : ℝ, (q : ℝ) ≤ t →
      |Chebyshev.theta t-t| ≤ (1/250 : ℝ)*t := by
    intro t ht
    have ht2 : 2 ≤ t := by linarith
    have ht0 : 0 ≤ t := by linarith
    have hlt : (32 : ℝ) < Real.log t := hlog.trans_le
      (Real.log_le_log (by linarith : (0 : ℝ)<q) ht)
    have hsquare : (1024 : ℝ) < Real.log t ^ 2 := by nlinarith
    have hcoeff : (793/200 : ℝ)/Real.log t^2 ≤ 1/250 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ)<Real.log t^2)).mpr
      nlinarith
    calc
      |Chebyshev.theta t-t| ≤ (793/200)*t/Real.log t^2 := (source t ht2).le
      _ = t*((793/200)/Real.log t^2) := by ring
      _ ≤ (1/250 : ℝ)*t := by nlinarith [mul_le_mul_of_nonneg_left hcoeff ht0]
  have hup : ∀ t ∈ Set.Icc (q : ℝ) r, Chebyshev.theta t ≤ (1+(1/250 : ℝ))*t := by
    intro t ht
    have hh := (abs_le.mp (uniform t ht.1)).2
    linarith
  have hleft : (q : ℝ)-IEANTN.primeThetaLeft q ≤ (1/250 : ℝ)*q+Real.log q := by
    have hh := (abs_le.mp (uniform q le_rfl)).1
    have hj : IEANTN.primeThetaLeft q = Chebyshev.theta (q : ℝ)-Real.log q :=
      ButheRepair.Analytic.prime_theta_left_eq_sub hq
    rw [hj]
    linarith
  have hf := factor_from_scaled_theta hq hqr (by norm_num : (0 : ℝ)≤1/250) hup hleft
  have hb : 2*(1/250 : ℝ)/Real.log q ≤ 1/4000 := by
    apply (div_le_iff₀ hlq).mpr
    linarith
  have hi : 1/(q : ℝ) ≤ 1/1000 := by
    apply (div_le_iff₀ (by linarith : (0 : ℝ)<q)).mpr
    linarith
  linarith

 theorem all_range_epsilon (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (largeInput : Abel.BKLNWCor11_2)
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
      have left := Global.prime_left_strict_21 finitePsi globalPsi hq hq1000 hqR
      have hqR1000 : (1000 : ℝ) ≤ q := by exact_mod_cast hq1000.le
      have upper : ∀ t ∈ Set.Icc (q : ℝ) r, Chebyshev.theta t ≤ t := by
        intro t ht
        exact Global.theta_le_self finitePsi globalPsi (by linarith [ht.1]) (ht.2.trans hrR)
      have he := epsilon_from_theta_upper hq hqr upper
      have envelope := epsilon_from_deficit hqR1000 left.le he
      have hf := factor_from_envelope hqR1000 envelope
      unfold factorCap at hf
      linarith
    · exact large_epsilon_factor largeInput hq
        (Abel.large_endpoint_forces_q (by omega) hpow).le hqr

end ButheRepair.FanPomerance.Final
