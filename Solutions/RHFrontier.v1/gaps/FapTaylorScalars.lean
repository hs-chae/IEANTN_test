/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ExplicitProfileResiduals

set_option autoImplicit false
noncomputable section
open Real Set
namespace RHFrontier.Scalars
open RH080Next.Explicit

def halfTaylorSignedUpper (F0 V μ2 μ4 A6 : ℝ) : ℝ :=
  V/(2*π^2) - F0*(1+log 2) +
    π^2*μ2/2*(log 2/3+1/9) -
    π^4*μ4/24*(log 2/5+1/25) +
    π^6*A6/720*(log 2/7+1/49)

def halfTaylorRationalCap : ℝ :=
  (507714/125000)/(2*(6283/2000)^2) - (999999999/1000000000)*(1+6931/10000) +
    (3927/1250)^2*(241/1000)/2*((1733/2500)/3+1/9) -
    (6283/2000)^4*(1/8)/24*((6931/10000)/5+1/25) +
    (3927/1250)^6*(3/25)/720*((1733/2500)/7+1/49)


theorem half_taylor_signed_upper (F0 V μ2 μ4 A6 : ℝ)
    (hF : (999999999/1000000000:ℝ) ≤ F0)
    (hV : V ≤ (507714/125000:ℝ)) (h2 : μ2 ≤ (241/1000:ℝ))
    (h4 : (1/8:ℝ) ≤ μ4) (h6 : A6 ≤ (3/25:ℝ)) :
    halfTaylorSignedUpper F0 V μ2 μ4 A6 ≤ -(2303/2000:ℝ) := by
  have hpilo : (6283/2000:ℝ) ≤ π := by linarith [pi_gt_d4]
  have hpihi : π ≤ (3927/1250:ℝ) := by linarith [pi_lt_d4]
  have hloglo : (6931/10000:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hloghi : log 2 ≤ (1733/2500:ℝ) := by linarith [log_two_lt_d9]
  have hlog0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have hF0 : 0 ≤ F0 := by linarith
  have h40 : 0 ≤ μ4 := by linarith
  have hden : 2*(6283/2000:ℝ)^2 ≤ 2*π^2 := by nlinarith [pi_pos]
  have hVcap : V/(2*π^2) ≤ (507714/125000:ℝ)/(2*(6283/2000:ℝ)^2) :=
    (div_le_div_of_nonneg_right hV (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
  have hcenter : (999999999/1000000000:ℝ)*(1+6931/10000) ≤ F0*(1+log 2) :=
    mul_le_mul hF (by linarith) (by norm_num) hF0
  have h2first : π^2*μ2/2*(log 2/3+1/9) ≤ π^2*(241/1000:ℝ)/2*(log 2/3+1/9) := by
    have h := mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ π^2/2*(log (2:ℝ)/3+1/9))
    nlinarith
  have h2last : π^2*(241/1000:ℝ)/2*(log 2/3+1/9) ≤
      (3927/1250:ℝ)^2*(241/1000)/2*((1733/2500)/3+1/9) := by
    gcongr
  have h4last : (6283/2000:ℝ)^4*(1/8)/24*((6931/10000)/5+1/25) ≤
      π^4*μ4/24*(log 2/5+1/25) := by
    gcongr
  have h6first : π^6*A6/720*(log 2/7+1/49) ≤ π^6*(3/25:ℝ)/720*(log 2/7+1/49) := by
    have h := mul_le_mul_of_nonneg_right h6
      (by positivity : 0 ≤ π^6/720*(log (2:ℝ)/7+1/49))
    nlinarith
  have h6last : π^6*(3/25:ℝ)/720*(log 2/7+1/49) ≤
      (3927/1250:ℝ)^6*(3/25)/720*((1733/2500)/7+1/49) := by
    gcongr
  have hnum : halfTaylorRationalCap ≤ -(2303/2000:ℝ) := by norm_num [halfTaylorRationalCap]
  have htotal : halfTaylorSignedUpper F0 V μ2 μ4 A6 ≤ halfTaylorRationalCap := by
    unfold halfTaylorSignedUpper halfTaylorRationalCap
    linarith
  exact htotal.trans hnum

theorem fap_taylor_constant_cap (c J H S : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ (4/5:ℝ))
    (hJ0 : 0 ≤ J) (hJ : J ≤ (20371547/1000000000:ℝ))
    (hH0 : 0 ≤ H) (hH : H ≤ (57139/500000:ℝ))
    (hS : S ≤ -(2303/2000:ℝ)) :
    explicitConstant c J H S 16 ≤ -(219/250:ℝ) := by
  have hold := fap_constant_cap c J H (-(10509/10000)) hc0 hc hJ0 hJ hH0 hH le_rfl
  unfold explicitConstant at hold ⊢
  linarith


private def finiteExpUpper (x : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, x^j/(j.factorial:ℝ))+
    x^n*((n+1:ℕ):ℝ)/((n.factorial:ℝ)*n)

theorem exp_le_finite_upper (x : ℝ) (n : ℕ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hn : 0 < n) : exp x ≤ finiteExpUpper x n := by
  simpa only [finiteExpUpper, Nat.cast_add, Nat.cast_one] using Real.exp_bound' hx hx1 hn

theorem exp_nat_upper (n : ℕ) : exp (n:ℝ) ≤ (27183/10000:ℝ)^n := by
  have he : exp 1 ≤ (27183/10000:ℝ) := by linarith [exp_one_lt_d9]
  have hp := pow_le_pow_left₀ (exp_pos 1).le he n
  rw [← exp_nat_mul] at hp
  simpa using hp

theorem log_08_179_lower : (427/100:ℝ) ≤ log (358/5:ℝ) := by
  have hf := exp_le_finite_upper (27/100) 6 (by norm_num) (by norm_num) (by norm_num)
  have hm := mul_le_mul (exp_nat_upper 4) hf (exp_pos _).le
    (by positivity : (0:ℝ) ≤ (27183/10000:ℝ)^4)
  have heq : exp 4 * exp (27/100) = exp (427/100:ℝ) := by rw [← exp_add]; norm_num
  simp only [Nat.cast_ofNat] at hm
  rw [heq] at hm
  have hr : (27183/10000:ℝ)^4 * finiteExpUpper (27/100) 6 ≤ (358/5:ℝ) := by
    norm_num [finiteExpUpper, Finset.sum_range_succ]
  exact (le_log_iff_exp_le (by norm_num)).mpr (hm.trans hr)

theorem log_074_66_lower : (319/100:ℝ) ≤ log (1221/50:ℝ) := by
  have hf := exp_le_finite_upper (19/100) 4 (by norm_num) (by norm_num) (by norm_num)
  have hm := mul_le_mul (exp_nat_upper 3) hf (exp_pos _).le
    (by positivity : (0:ℝ) ≤ (27183/10000:ℝ)^3)
  have heq : exp 3 * exp (19/100) = exp (319/100:ℝ) := by rw [← exp_add]; norm_num
  simp only [Nat.cast_ofNat] at hm
  rw [heq] at hm
  have hr : (27183/10000:ℝ)^3 * finiteExpUpper (19/100) 4 ≤ (1221/50:ℝ) := by
    norm_num [finiteExpUpper, Finset.sum_range_succ]
  exact (le_log_iff_exp_le (by norm_num)).mpr (hm.trans hr)

theorem log_075_75_lower : (16683/5000:ℝ) ≤ log (225/8:ℝ) := by
  have hf := exp_le_finite_upper (1683/5000) 8 (by norm_num) (by norm_num) (by norm_num)
  have hm := mul_le_mul (exp_nat_upper 3) hf (exp_pos _).le
    (by positivity : (0:ℝ) ≤ (27183/10000:ℝ)^3)
  have heq : exp 3 * exp (1683/5000) = exp (16683/5000:ℝ) := by rw [← exp_add]; norm_num
  simp only [Nat.cast_ofNat] at hm
  rw [heq] at hm
  have hr : (27183/10000:ℝ)^3 * finiteExpUpper (1683/5000) 8 ≤ (225/8:ℝ) := by
    norm_num [finiteExpUpper, Finset.sum_range_succ]
  exact (le_log_iff_exp_le (by norm_num)).mpr (hm.trans hr)

theorem residual_cap_mono (c t D0 D U K K0 : ℝ)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hD : D0 ≤ D) (hK : K ≤ K0) :
    explicitResidual c D0 U K0 t ≤ explicitResidual c D U K t := by
  have hm := mul_le_mul_of_nonneg_right hD (mul_nonneg hc ht)
  unfold explicitResidual
  nlinarith

theorem fap_08_taylor_residual (D K t : ℝ)
    (hD : (574071/625000:ℝ) ≤ D) (hK : K ≤ -(219/250:ℝ))
    (ht : t ∈ Icc (42:ℝ) 179) :
    (1/1000000:ℝ) ≤ explicitResidual (4/5) D (3909/5000) K t := by
  have hleft : (1/1000000:ℝ) ≤
      explicitResidual (4/5) (574071/625000) (3909/5000) (-(219/250)) 42 := by
    norm_num [explicitResidual]
    nlinarith [log_slab_left_lower]
  have hright : (1/1000000:ℝ) ≤
      explicitResidual (4/5) (574071/625000) (3909/5000) (-(219/250)) 179 := by
    norm_num [explicitResidual]
    nlinarith [log_08_179_lower]
  have hslab := explicitResidual_slab_lower (4/5) (574071/625000) (3909/5000)
    (-(219/250)) 42 179 t (by norm_num) (by norm_num) (by norm_num) ht
  exact (le_min hleft hright).trans (hslab.trans
    (residual_cap_mono _ _ _ _ _ _ _ (by norm_num) (by linarith [ht.1]) hD hK))

theorem fap_074_taylor_residual (D K t : ℝ)
    (hD : (574071/625000:ℝ) ≤ D) (hK : K ≤ -(219/250:ℝ))
    (ht : t ∈ Icc (42:ℝ) 66) :
    (1/1000000:ℝ) ≤ explicitResidual (37/50) D (3909/5000) K t := by
  have hleft : (1/1000000:ℝ) ≤
      explicitResidual (37/50) (574071/625000) (3909/5000) (-(219/250)) 42 := by
    norm_num [explicitResidual]
    nlinarith [two_le_log_of_fifteen_le (777/50) (by norm_num)]
  have hright : (1/1000000:ℝ) ≤
      explicitResidual (37/50) (574071/625000) (3909/5000) (-(219/250)) 66 := by
    norm_num [explicitResidual]
    nlinarith [log_074_66_lower]
  have hslab := explicitResidual_slab_lower (37/50) (574071/625000) (3909/5000)
    (-(219/250)) 42 66 t (by norm_num) (by norm_num) (by norm_num) ht
  exact (le_min hleft hright).trans (hslab.trans
    (residual_cap_mono _ _ _ _ _ _ _ (by norm_num) (by linarith [ht.1]) hD hK))

theorem fap_075_taylor_residual (D K t : ℝ)
    (hD : (574071/625000:ℝ) ≤ D) (hK : K ≤ -(219/250:ℝ))
    (ht : t ∈ Icc (42:ℝ) 75) :
    (1/1000000:ℝ) ≤ explicitResidual (3/4) D (3909/5000) K t := by
  have hleft : (1/1000000:ℝ) ≤
      explicitResidual (3/4) (574071/625000) (3909/5000) (-(219/250)) 42 := by
    norm_num [explicitResidual]
    nlinarith [two_le_log_of_fifteen_le (63/4) (by norm_num)]
  have hright : (1/1000000:ℝ) ≤
      explicitResidual (3/4) (574071/625000) (3909/5000) (-(219/250)) 75 := by
    norm_num [explicitResidual]
    nlinarith [log_075_75_lower]
  have hslab := explicitResidual_slab_lower (3/4) (574071/625000) (3909/5000)
    (-(219/250)) 42 75 t (by norm_num) (by norm_num) (by norm_num) ht
  exact (le_min hleft hright).trans (hslab.trans
    (residual_cap_mono _ _ _ _ _ _ _ (by norm_num) (by linarith [ht.1]) hD hK))

#print axioms half_taylor_signed_upper
#print axioms fap_taylor_constant_cap
#print axioms log_08_179_lower
#print axioms log_074_66_lower
#print axioms log_075_75_lower
#print axioms fap_08_taylor_residual
#print axioms fap_074_taylor_residual
#print axioms fap_075_taylor_residual
end RHFrontier.Scalars
