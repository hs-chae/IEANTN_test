/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PocketCubeGeometry

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set IEANTN.PrimeWindows
open RH080.Estimates
namespace CubeCollars

theorem log_le_half_sqrt_add_one {b : ℝ} (hb : 0 < b) :
    log b ≤ sqrt b / 2 + 1 := by
  have hh := log_le_sub_one_of_pos (show 0 < sqrt b/4 by positivity)
  rw [log_div (by positivity : sqrt b ≠ 0) (by norm_num), log_sqrt hb.le, log_four_eq] at hh
  linarith [log_two_lt_d9]

theorem finite_log_bound {b : ℝ} (hb : 0 < b) (hB : b ≤ (10:ℝ)^19) : log b ≤ 44 := by
  apply (log_le_iff_le_exp hb).mpr
  apply hB.trans
  rw [show exp (44:ℝ) = (exp 1)^44 from exp_integer 44]
  exact (by norm_num : (10:ℝ)^19 ≤ (2.7182818283:ℝ)^44).trans
    (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)

theorem sqrt_add_width {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    sqrt (a+d*sqrt a) ≤ sqrt a+d/2 := by
  apply (sqrt_le_iff).2
  exact ⟨by positivity, by nlinarith only [sq_sqrt ha, sq_nonneg d]⟩

theorem theta_diff_buthe (P : ButheTheta1617) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : 1423 ≤ b) (hB : b ≤ (10:ℝ)^19) :
    b-a-(39/20:ℝ)*sqrt b+(1/20:ℝ)*sqrt a < Chebyshev.theta b - Chebyshev.theta a := by
  have hlo := P.1 b hb hB
  have hup := P.2 a ha (hab.trans hB)
  linarith only [hlo,hup]

theorem open_count_of_weight {a b q : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hw : (q+1)*log b < Chebyshev.theta b-Chebyshev.theta a) :
    q < ((primesBetween a b).card:ℝ) := by
  have hb := ha.trans hab
  have hc := theta_sub_le_open_count (by linarith) hab hb
  change Chebyshev.theta b - Chebyshev.theta a ≤
    (((primesBetween a b).card:ℝ)+1)*log b at hc
  by_contra! h
  have hh := mul_le_mul_of_nonneg_right (add_le_add_right h 1) (log_nonneg hb)
  linarith only [hw,hc,hh]

theorem buthe_short_right (P : ButheTheta1617) {a : ℝ} (ha : (41:ℝ)^2 ≤ a)
    (hB : a+(5/2:ℝ)*sqrt a ≤ (10:ℝ)^19) :
    0 < (primesBetween a (a+(5/2:ℝ)*sqrt a)).card := by
  let b := a+(5/2:ℝ)*sqrt a
  have ha0 : 0 ≤ a := by linarith
  have h41 : (41:ℝ) ≤ sqrt a := (le_sqrt (by norm_num) ha0).mpr ha
  have hsq : sqrt b ≤ sqrt a+(5/4:ℝ) := by
    have h := sqrt_add_width ha0 (by norm_num : (0:ℝ) ≤ 5/2)
    change sqrt b ≤ _
    linarith only [h]
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have hwb := theta_diff_buthe P (by linarith : 1 ≤ a) hab (by linarith : 1423 ≤ b) hB
  have hl := log_le_half_sqrt_add_one (by linarith : 0 < b)
  have hw : (0+1)*log b < Chebyshev.theta b-Chebyshev.theta a := by
    dsimp [b] at hwb
    linarith only [hwb,hl,hsq,h41]
  exact_mod_cast open_count_of_weight (by linarith : 1 ≤ a) hab hw

theorem buthe_short_left (P : ButheTheta1617) {b : ℝ} (hb : (41:ℝ)^2 ≤ b)
    (ha : 1 ≤ b-(5/2:ℝ)*sqrt b) (hB : b ≤ (10:ℝ)^19) :
    0 < (primesBetween (b-(5/2:ℝ)*sqrt b) b).card := by
  let a := b-(5/2:ℝ)*sqrt b
  have h41 : (41:ℝ) ≤ sqrt b := (le_sqrt (by norm_num) (by linarith)).mpr hb
  have hab : a ≤ b := sub_le_self _ (by positivity)
  have hwb := theta_diff_buthe P ha hab (by linarith : 1423 ≤ b) hB
  have hl := log_le_half_sqrt_add_one (by linarith : 0 < b)
  have hw : (0+1)*log b < Chebyshev.theta b-Chebyshev.theta a := by
    linarith only [hwb,hl,h41,sqrt_nonneg a]
  exact_mod_cast open_count_of_weight ha hab hw

theorem buthe_rank_right (P : ButheTheta1617) {a : ℝ} (ha : (64:ℝ)^2 ≤ a)
    (hB : a+5*sqrt a ≤ (10:ℝ)^19) :
    (1/20:ℝ)*sqrt a < ((primesBetween a (a+5*sqrt a)).card:ℝ) := by
  let b := a+5*sqrt a
  have ha0 : 0 ≤ a := by linarith
  have h64 : (64:ℝ) ≤ sqrt a := (le_sqrt (by norm_num) ha0).mpr ha
  have hsq : sqrt b ≤ sqrt a+(5/2:ℝ) := sqrt_add_width ha0 (by norm_num)
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have hwb := theta_diff_buthe P (by linarith : 1 ≤ a) hab (by linarith : 1423 ≤ b) hB
  have hl := finite_log_bound (by linarith : 0 < b) hB
  apply open_count_of_weight (by linarith : 1 ≤ a) hab
  have hL := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1/20:ℝ)*sqrt a+1)
  dsimp [b] at hwb
  linarith only [hwb,hL,hsq,h64]

theorem buthe_rank_left (P : ButheTheta1617) {b : ℝ} (hb : (64:ℝ)^2 ≤ b)
    (ha : 1 ≤ b-5*sqrt b) (hB : b ≤ (10:ℝ)^19) :
    (1/20:ℝ)*sqrt b < ((primesBetween (b-5*sqrt b) b).card:ℝ) := by
  let a := b-5*sqrt b
  have h64 : (64:ℝ) ≤ sqrt b := (le_sqrt (by norm_num) (by linarith)).mpr hb
  have hab : a ≤ b := sub_le_self _ (by positivity)
  have hwb := theta_diff_buthe P ha hab (by linarith : 1423 ≤ b) hB
  have hl := finite_log_bound (by linarith : 0 < b) hB
  apply open_count_of_weight ha hab
  have hL := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1/20:ℝ)*sqrt b+1)
  linarith only [hwb,hL,h64,sqrt_nonneg a]

#print axioms buthe_short_right
#print axioms buthe_short_left
#print axioms buthe_rank_right
#print axioms buthe_rank_left
end CubeCollars
