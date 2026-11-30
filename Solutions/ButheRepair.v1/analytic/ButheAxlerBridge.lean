/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheLeeBridge
import A04SignedTheta
import IEANTN.Nodes.Buthe.v1.Conclusions

/-! The high finite-range step in Axler Theorem1, with a valid stronger input.
This does not prove Axler's separate finite checks below the new onset or his
analytic tail above1e19. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set Finset
namespace ButheRepair.Axler
open ButheRepair.Analytic

theorem exp_lower_numeric {r B : ℝ} (n m : ℕ) (hr : 0 ≤ r)
    (hcalc : B ≤ (2.7182818283 : ℝ)^n *
      (∑ i ∈ range m, r^i / (i.factorial : ℝ))) : B ≤ exp ((n : ℝ) + r) := by
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) exp_one_gt_d9.le n
  rw [← exp_nat_mul] at he
  simp only [mul_one] at he
  exact hcalc.trans ((mul_le_mul he (sum_le_exp_of_nonneg hr m)
    (Finset.sum_nonneg (fun i _ => by positivity)) (exp_nonneg _)).trans_eq (exp_add _ _).symm)

/-- A reusable exponential-versus-cubic transfer; no numerical leaf. -/
theorem scalar_from_onset {a B c L : ℝ} (ha : 6 ≤ a) (hL : a ≤ L)
    (hc : 0 ≤ c) (hbase : B ≤ exp (a / 2))
    (hscalar : c * a^3 < (3 / 20 : ℝ) * B) :
    c * L^3 < (3 / 20 : ℝ) * exp (L / 2) := by
  let t : ℝ := L - a
  let P : ℝ := 1 + t / 2 + t^2 / 8 + t^3 / 48
  have ht : 0 ≤ t := sub_nonneg.mpr hL
  have hP : 0 < P := by dsimp [P]; positivity
  have hsmall : P ≤ exp (t / 2) := by
    have h := sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ t / 2) 4
    norm_num [Finset.sum_range_succ] at h
    dsimp [P]
    convert h using 1 <;> ring
  have he : B * P ≤ exp (L / 2) := by
    have h := mul_le_mul hbase hsmall hP.le (exp_nonneg _)
    have hid : exp (a / 2) * exp (t / 2) = exp (L / 2) := by
      rw [← exp_add]
      congr 1
      dsimp [t]
      ring
    exact h.trans_eq hid
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hcoef1 : 0 ≤ a^3 / 2 - 3 * a^2 := by
    nlinarith only [mul_nonneg (by linarith only [ha] : 0 ≤ a - 6) (sq_nonneg a)]
  have hcoef2 : 0 ≤ a^3 / 8 - 3 * a := by
    have ha2 : 24 ≤ a^2 := by nlinarith only [ha, sq_nonneg (a - 6)]
    nlinarith only [mul_nonneg ha0 (sub_nonneg.mpr ha2)]
  have hcoef3 : 0 ≤ a^3 / 48 - 1 := by
    have ha3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) ha 3
    norm_num at ha3
    linarith only [ha3]
  have hid : a^3 * P - L^3 =
      t * (a^3 / 2 - 3 * a^2) + t^2 * (a^3 / 8 - 3 * a) +
        t^3 * (a^3 / 48 - 1) := by
    dsimp [P, t]
    ring
  have hpoly : L^3 ≤ a^3 * P := by
    have hp : 0 ≤ a^3 * P - L^3 := by
      rw [hid]
      exact add_nonneg (add_nonneg (mul_nonneg ht hcoef1)
        (mul_nonneg (sq_nonneg t) hcoef2)) (mul_nonneg (pow_nonneg ht 3) hcoef3)
    linarith only [hp]
  have scaled := mul_le_mul_of_nonneg_left hpoly hc
  have strict := mul_lt_mul_of_pos_right hscalar hP
  have late := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 3 / 20)
  nlinarith only [scaled, strict, late]

theorem exp_base_lower : (738155 / 4 : ℝ) ≤ exp ((2425123 / 100000 : ℝ) / 2) := by
  have h := exp_lower_numeric (r := 25123 / 200000) (B := 738155 / 4) 12 6
    (by norm_num) (by norm_num [Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem scalar_comparison {L : ℝ} (hL : (2425123 / 100000 : ℝ) ≤ L) :
    (388157 / 200000 : ℝ) * L^3 < (3 / 20 : ℝ) * exp (L / 2) := by
  exact scalar_from_onset (a := 2425123 / 100000) (B := 738155 / 4)
    (by norm_num) hL (by norm_num) exp_base_lower (by norm_num)

theorem axler_from_scalar {c a x : ℝ} (hx : exp a ≤ x) (ha : 0 < a)
    (scalar : ∀ L : ℝ, a ≤ L → c * L^3 < (3 / 20 : ℝ) * exp (L / 2))
    (hcap : x - Chebyshev.theta x ≤ c * sqrt x) :
    x - (3 / 20 : ℝ) * x / (log x)^3 < Chebyshev.theta x := by
  have hx0 : 0 < x := (exp_pos a).trans_le hx
  have hL : a ≤ log x := (le_log_iff_exp_le hx0).mpr hx
  have hs : exp (log x / 2) = sqrt x := by
    rw [← root_two x, root, Real.rpow_def_of_pos hx0]
    congr 1
  have bound := scalar (log x) hL
  rw [hs] at bound
  have hp : 0 < (log x)^3 := pow_pos (ha.trans_le hL) 3
  have multiplied := mul_lt_mul_of_pos_right bound (sqrt_pos.mpr hx0)
  have strict : c * sqrt x < (3 / 20 : ℝ) * x / (log x)^3 := by
    apply (lt_div_iff₀ hp).mpr
    nlinarith only [multiplied, sq_sqrt hx0.le]
  linarith only [strict, hcap]

/-- Repaired and extended high finite-range Axler step.
The only numerical assumptions are the separate valid psi and Table1 inputs. -/
theorem axler_restricted (global : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds) {x : ℝ}
    (hx : exp (2425123 / 100000 : ℝ) ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    x - (3 / 20 : ℝ) * x / (log x)^3 < Chebyshev.theta x := by
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 738155 / 4) exp_base_lower 2
  rw [← exp_nat_mul] at hp
  norm_num only [Nat.cast_ofNat] at hp
  have hxlo : (10 : ℝ)^10 ≤ x := by norm_num at hp ⊢; linarith only [hp, hx]
  have hData : SignedTheta.table1 = Buthe.v1.table_1 := by
    norm_num [SignedTheta.table1, Buthe.v1.table_1]
  have hT : SignedTheta.Table1 := by
    simpa only [SignedTheta.Table1, Buthe.v1.table_1_interval_bounds, hData] using table
  have hP : SignedTheta.ButhePsi := global
  have cap := (SignedTheta.cap_global hP hT hxlo hX).2
  norm_num at cap
  exact axler_from_scalar hx (by norm_num) (fun L hL => scalar_comparison hL)
    (by linarith only [cap])

/-- Preserving the useful second Table1 row shrinks the direct-computation window further. -/
theorem exp_row20_lower : (751001 / 5 : ℝ) ≤ exp ((476789 / 20000 : ℝ) / 2) := by
  have h := exp_lower_numeric (r := 36789 / 40000) (B := 751001 / 5) 11 14
    (by norm_num) (by norm_num [Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem axler_row20 (global : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds) {x : ℝ}
    (hx : exp (476789 / 20000 : ℝ) ≤ x) (hX : x ≤ 40000000000) :
    x - (3 / 20 : ℝ) * x / (log x)^3 < Chebyshev.theta x := by
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 751001 / 5) exp_row20_lower 2
  rw [← exp_nat_mul] at hp
  norm_num only [Nat.cast_ofNat] at hp
  have hxlo : 20000000000 ≤ x := by norm_num at hp; linarith only [hp, hx]
  have hData : SignedTheta.table1 = Buthe.v1.table_1 := by
    norm_num [SignedTheta.table1, Buthe.v1.table_1]
  have hT : SignedTheta.Table1 := by
    simpa only [SignedTheta.Table1, Buthe.v1.table_1_interval_bounds, hData] using table
  have hP : SignedTheta.ButhePsi := global
  have cap := (SignedTheta.theta_table_caps hP hT
    (p := ((20000000000, -0.75, 0.64), 0.264253, 1.662924))
    (by norm_num [SignedTheta.thetaCaps]) hxlo (by norm_num; exact hX)
    (by norm_num; linarith only [hxlo]) (by norm_num; linarith only [hX])).2
  norm_num at cap
  apply axler_from_scalar (c := 415731 / 250000) hx (by norm_num) ?_
    (by linarith only [cap])
  intro L hL
  exact scalar_from_onset (a := 476789 / 20000) (B := 751001 / 5)
    (by norm_num) hL (by norm_num) exp_row20_lower (by norm_num)

theorem onset_global_le : exp (2425123 / 100000 : ℝ) ≤ 34054600000 := by
  have h := ButheRepair.Lee.log_lower_numeric (N := 34054600000)
    (r := 25123 / 100000) (by norm_num) 24 (by norm_num) (by norm_num)
    (by norm_num [ButheRepair.Lee.expSmallUpper, Finset.sum_range_succ])
  have he := (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 34054600000)).mp h
  norm_num at he ⊢
  exact he

theorem onset_row20_le : exp (476789 / 20000 : ℝ) ≤ 22560200000 := by
  have h := ButheRepair.Lee.log_lower_numeric (N := 22560200000)
    (r := 16789 / 20000) (by norm_num) 23 (by norm_num) (by norm_num)
    (by norm_num [ButheRepair.Lee.expSmallUpper, Finset.sum_range_succ])
  have he := (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 22560200000)).mp h
  norm_num at he ⊢
  exact he

/-- This is a repaired critical step, not a new improvement of Axler's published
full Theorem1 onset19035709163, whose lower finite bridge is a separate input. -/
theorem axler_piecewise (global : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds) {x : ℝ}
    (hx : 22560200000 ≤ x) (hX : x ≤ (10 : ℝ)^19) :
    x - (3 / 20 : ℝ) * x / (log x)^3 < Chebyshev.theta x := by
  by_cases early : x ≤ 40000000000
  · exact axler_row20 global table (onset_row20_le.trans hx) early
  · exact axler_restricted global table
      (onset_global_le.trans (by linarith only [early])) hX

#print axioms scalar_from_onset
#print axioms axler_restricted
#print axioms axler_row20
#print axioms axler_piecewise
end ButheRepair.Axler
