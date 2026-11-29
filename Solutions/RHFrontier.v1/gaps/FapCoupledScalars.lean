/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FapTaylorScalars
import LogNormCoupling
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace RHFrontier.CoupledScalars
open RH080Next.Explicit

def rationalCap : ℝ :=
  (507714 / 125000) / (4 * (6283 / 2000) ^ 2) +
    (3909 / 5000) * (1733 / 2500) -
    (999999999 / 1000000000) * (1 + 2 * (6931 / 10000)) +
    (3927 / 1250) ^ 2 * (241 / 1000) * ((1733 / 2500) / 3 + 1 / 18) -
    (6283 / 2000) ^ 4 * (1 / 8) * ((6931 / 10000) / 60 + 1 / 600) +
    (3927 / 1250) ^ 6 * (3 / 25) * ((1733 / 2500) / 2520 + 1 / 35280)

theorem bound_of_coupled_expression (F0 V μ2 μ4 A6 U S : ℝ)
    (hF : (999999999 / 1000000000 : ℝ) ≤ F0)
    (hV : V ≤ (507714 / 125000 : ℝ)) (h2 : μ2 ≤ (241 / 1000 : ℝ))
    (h4 : (1 / 8 : ℝ) ≤ μ4) (h6 : A6 ≤ (3 / 25 : ℝ))
    (hU : U ≤ (3909 / 5000 : ℝ))
    (hS : S ≤ V / (4 * π ^ 2) + U * log 2 - F0 * (1 + 2 * log 2) +
      π ^ 2 * μ2 * (log 2 / 3 + 1 / 18) -
      π ^ 4 * μ4 * (log 2 / 60 + 1 / 600) +
      π ^ 6 * A6 * (log 2 / 2520 + 1 / 35280)) :
    S ≤ -(237 / 200 : ℝ) := by
  have hpilo : (6283 / 2000 : ℝ) ≤ π := by linarith [pi_gt_d4]
  have hpihi : π ≤ (3927 / 1250 : ℝ) := by linarith [pi_lt_d4]
  have hloglo : (6931 / 10000 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hloghi : log 2 ≤ (1733 / 2500 : ℝ) := by linarith [log_two_lt_d9]
  have hlog0 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hF0 : 0 ≤ F0 := by linarith
  have h40 : 0 ≤ μ4 := by linarith
  have hden : 4 * (6283 / 2000 : ℝ) ^ 2 ≤ 4 * π ^ 2 := by
    nlinarith [pi_pos]
  have hVcap : V / (4 * π ^ 2) ≤
      (507714 / 125000 : ℝ) / (4 * (6283 / 2000 : ℝ) ^ 2) :=
    (div_le_div_of_nonneg_right hV (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
  have hUfirst := mul_le_mul_of_nonneg_right hU hlog0
  have hUlast := mul_le_mul_of_nonneg_left hloghi
    (by norm_num : (0 : ℝ) ≤ 3909 / 5000)
  have hcenter : (999999999 / 1000000000 : ℝ) * (1 + 2 * (6931 / 10000)) ≤
      F0 * (1 + 2 * log 2) :=
    mul_le_mul hF (by linarith) (by norm_num) hF0
  have h2first : π ^ 2 * μ2 * (log 2 / 3 + 1 / 18) ≤
      π ^ 2 * (241 / 1000 : ℝ) * (log 2 / 3 + 1 / 18) := by
    have h := mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ π ^ 2 * (log (2 : ℝ) / 3 + 1 / 18))
    nlinarith
  have h2last : π ^ 2 * (241 / 1000 : ℝ) * (log 2 / 3 + 1 / 18) ≤
      (3927 / 1250 : ℝ) ^ 2 * (241 / 1000) * ((1733 / 2500) / 3 + 1 / 18) := by
    gcongr
  have h4last : (6283 / 2000 : ℝ) ^ 4 * (1 / 8) *
      ((6931 / 10000) / 60 + 1 / 600) ≤
      π ^ 4 * μ4 * (log 2 / 60 + 1 / 600) := by
    gcongr
  have h6first : π ^ 6 * A6 * (log 2 / 2520 + 1 / 35280) ≤
      π ^ 6 * (3 / 25 : ℝ) * (log 2 / 2520 + 1 / 35280) := by
    have h := mul_le_mul_of_nonneg_right h6
      (by positivity : 0 ≤ π ^ 6 * (log (2 : ℝ) / 2520 + 1 / 35280))
    nlinarith
  have h6last : π ^ 6 * (3 / 25 : ℝ) * (log 2 / 2520 + 1 / 35280) ≤
      (3927 / 1250 : ℝ) ^ 6 * (3 / 25) * ((1733 / 2500) / 2520 + 1 / 35280) := by
    gcongr
  have hnum : rationalCap ≤ -(237 / 200 : ℝ) := by norm_num [rationalCap]
  have htotal : S ≤ rationalCap := by
    unfold rationalCap
    linarith
  exact htotal.trans hnum

theorem coupled_taylor_upper (F0 V μ2 μ4 A6 U : ℝ)
    (hF : (999999999 / 1000000000 : ℝ) ≤ F0)
    (hV : V ≤ (507714 / 125000 : ℝ)) (h2 : μ2 ≤ (241 / 1000 : ℝ))
    (h4 : (1 / 8 : ℝ) ≤ μ4) (h6 : A6 ≤ (3 / 25 : ℝ))
    (hU : U ≤ (3909 / 5000 : ℝ)) :
    RHFrontier.NormCoupling.coupledTaylorUpper F0 V μ2 μ4 A6 U ≤ -(237 / 200 : ℝ) :=
  bound_of_coupled_expression F0 V μ2 μ4 A6 U _ hF hV h2 h4 h6 hU le_rfl

end RHFrontier.CoupledScalars

#print axioms RHFrontier.CoupledScalars.bound_of_coupled_expression
#print axioms RHFrontier.CoupledScalars.coupled_taylor_upper
