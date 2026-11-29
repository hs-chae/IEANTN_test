/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FapCoupledScalars
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace RHFrontier.CoupledScalars
open RH080Next.Explicit

def blockDenomLower : ℝ := 1 - 2 * (13863 / 5000 : ℝ) / 42

def constantUpper (C : ℝ) : ℝ := -(237 / 200 : ℝ) +
  explicitPenalty * (20371547 / 1000000000) * C * (13863 / 5000) / blockDenomLower +
  2 * explicitPenalty * (57139 / 500000) / (16 * blockDenomLower) + 3 / 2500

theorem explicit_constant_upper (c C J H S : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ C)
    (hJ : J ≤ (20371547 / 1000000000 : ℝ))
    (hH : H ≤ (57139 / 500000 : ℝ)) (hS : S ≤ -(237 / 200 : ℝ)) :
    explicitConstant c J H S 16 ≤ constantUpper C := by
  have hC0 : 0 ≤ C := hc0.trans hc
  have hqlo : 0 < blockDenomLower := by norm_num [blockDenomLower]
  have hlog0 : 0 ≤ log (16 : ℝ) := log_nonneg (by norm_num)
  have hq : blockDenomLower ≤ mvBlockDenom 16 42 := by
    unfold mvBlockDenom blockDenomLower
    linarith [log_sixteen_upper]
  have hq0 : 0 < mvBlockDenom 16 42 := hqlo.trans_le hq
  have hJC := mul_le_mul hJ hc hc0
    (by norm_num : (0 : ℝ) ≤ 20371547 / 1000000000)
  have h1 := mul_le_mul hJC log_sixteen_upper hlog0
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20371547 / 1000000000) hC0)
  have hnum1 : explicitPenalty * J * c * log 16 ≤
      explicitPenalty * (20371547 / 1000000000 : ℝ) * C * (13863 / 5000) := by
    have h2 := mul_le_mul_of_nonneg_left h1
      (by norm_num [explicitPenalty] : 0 ≤ explicitPenalty)
    nlinarith
  have hcapnum1 : 0 ≤ explicitPenalty * (20371547 / 1000000000 : ℝ) * C *
      (13863 / 5000) := by unfold explicitPenalty; positivity
  have hfrac1 : explicitPenalty * J * c * log 16 / mvBlockDenom 16 42 ≤
      explicitPenalty * (20371547 / 1000000000 : ℝ) * C * (13863 / 5000) /
        blockDenomLower :=
    (div_le_div_of_nonneg_right hnum1 hq0.le).trans
      (div_le_div_of_nonneg_left hcapnum1 hqlo hq)
  have hnum2 : 2 * explicitPenalty * H ≤
      2 * explicitPenalty * (57139 / 500000 : ℝ) :=
    mul_le_mul_of_nonneg_left hH (by norm_num [explicitPenalty])
  have hcapnum2 : 0 ≤ 2 * explicitPenalty * (57139 / 500000 : ℝ) := by
    norm_num [explicitPenalty]
  have hfrac2 : 2 * explicitPenalty * H / (16 * mvBlockDenom 16 42) ≤
      2 * explicitPenalty * (57139 / 500000 : ℝ) / (16 * blockDenomLower) :=
    (div_le_div_of_nonneg_right hnum2 (by positivity)).trans
      (div_le_div_of_nonneg_left hcapnum2 (by positivity)
        (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 16)))
  unfold explicitConstant constantUpper
  linarith

theorem constant_cap_08 (c J H S : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ (4 / 5 : ℝ))
    (hJ : J ≤ (20371547 / 1000000000 : ℝ))
    (hH : H ≤ (57139 / 500000 : ℝ)) (hS : S ≤ -(237 / 200 : ℝ)) :
    explicitConstant c J H S 16 ≤ -(1819 / 2000 : ℝ) := by
  have h := explicit_constant_upper c (4 / 5) J H S hc0 hc hJ hH hS
  have hn : constantUpper (4 / 5) ≤ -(1819 / 2000 : ℝ) := by
    norm_num [constantUpper, blockDenomLower, explicitPenalty]
  exact h.trans hn

theorem constant_cap_074 (c J H S : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ (37 / 50 : ℝ))
    (hJ : J ≤ (20371547 / 1000000000 : ℝ))
    (hH : H ≤ (57139 / 500000 : ℝ)) (hS : S ≤ -(237 / 200 : ℝ)) :
    explicitConstant c J H S 16 ≤ -(37 / 40 : ℝ) := by
  have h := explicit_constant_upper c (37 / 50) J H S hc0 hc hJ hH hS
  have hn : constantUpper (37 / 50) ≤ -(37 / 40 : ℝ) := by
    norm_num [constantUpper, blockDenomLower, explicitPenalty]
  exact h.trans hn

theorem constant_cap_075 (c J H S : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ (3 / 4 : ℝ))
    (hJ : J ≤ (20371547 / 1000000000 : ℝ))
    (hH : H ≤ (57139 / 500000 : ℝ)) (hS : S ≤ -(237 / 200 : ℝ)) :
    explicitConstant c J H S 16 ≤ -(461 / 500 : ℝ) := by
  have h := explicit_constant_upper c (3 / 4) J H S hc0 hc hJ hH hS
  have hn : constantUpper (3 / 4) ≤ -(461 / 500 : ℝ) := by
    norm_num [constantUpper, blockDenomLower, explicitPenalty]
  exact h.trans hn

private def finiteExpUpper (x : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)) +
    x ^ n * ((n + 1 : ℕ) : ℝ) / ((n.factorial : ℝ) * n)

private theorem exp_le_upper (x : ℝ) (n : ℕ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hn : 0 < n) : exp x ≤ finiteExpUpper x n := by
  simpa only [finiteExpUpper, Nat.cast_add, Nat.cast_one] using Real.exp_bound' hx hx1 hn

theorem log_08_181_lower : (107 / 25 : ℝ) ≤ log (362 / 5 : ℝ) := by
  have hf := exp_le_upper (7 / 25) 6 (by norm_num) (by norm_num) (by norm_num)
  have hm := mul_le_mul (RHFrontier.Scalars.exp_nat_upper 4) hf (exp_pos _).le
    (by positivity : (0 : ℝ) ≤ (27183 / 10000 : ℝ) ^ 4)
  have heq : exp 4 * exp (7 / 25) = exp (107 / 25 : ℝ) := by
    rw [← exp_add]; norm_num
  simp only [Nat.cast_ofNat] at hm
  rw [heq] at hm
  have hr : (27183 / 10000 : ℝ) ^ 4 * finiteExpUpper (7 / 25) 6 ≤ (362 / 5 : ℝ) := by
    norm_num [finiteExpUpper, Finset.sum_range_succ]
  exact (le_log_iff_exp_le (by norm_num)).mpr (hm.trans hr)

theorem log_074_67_lower : (321 / 100 : ℝ) ≤ log (2479 / 100 : ℝ) := by
  have hf := exp_le_upper (21 / 100) 4 (by norm_num) (by norm_num) (by norm_num)
  have hm := mul_le_mul (RHFrontier.Scalars.exp_nat_upper 3) hf (exp_pos _).le
    (by positivity : (0 : ℝ) ≤ (27183 / 10000 : ℝ) ^ 3)
  have heq : exp 3 * exp (21 / 100) = exp (321 / 100 : ℝ) := by
    rw [← exp_add]; norm_num
  simp only [Nat.cast_ofNat] at hm
  rw [heq] at hm
  have hr : (27183 / 10000 : ℝ) ^ 3 * finiteExpUpper (21 / 100) 4 ≤
      (2479 / 100 : ℝ) := by
    norm_num [finiteExpUpper, Finset.sum_range_succ]
  exact (le_log_iff_exp_le (by norm_num)).mpr (hm.trans hr)

theorem log_075_76_lower : (167 / 50 : ℝ) ≤ log (57 / 2 : ℝ) := by
  have hf := exp_le_upper (17 / 50) 8 (by norm_num) (by norm_num) (by norm_num)
  have hm := mul_le_mul (RHFrontier.Scalars.exp_nat_upper 3) hf (exp_pos _).le
    (by positivity : (0 : ℝ) ≤ (27183 / 10000 : ℝ) ^ 3)
  have heq : exp 3 * exp (17 / 50) = exp (167 / 50 : ℝ) := by
    rw [← exp_add]; norm_num
  simp only [Nat.cast_ofNat] at hm
  rw [heq] at hm
  have hr : (27183 / 10000 : ℝ) ^ 3 * finiteExpUpper (17 / 50) 8 ≤ (57 / 2 : ℝ) := by
    norm_num [finiteExpUpper, Finset.sum_range_succ]
  exact (le_log_iff_exp_le (by norm_num)).mpr (hm.trans hr)

private theorem from_endpoints (c b D K K0 t : ℝ) (hc : 0 < c)
    (hD : (574071 / 625000 : ℝ) ≤ D) (hK : K ≤ K0) (ht : t ∈ Icc (42 : ℝ) b)
    (hleft : (1 / 1000000 : ℝ) ≤
      explicitResidual c (574071 / 625000) (3909 / 5000) K0 42)
    (hright : (1 / 1000000 : ℝ) ≤
      explicitResidual c (574071 / 625000) (3909 / 5000) K0 b) :
    (1 / 1000000 : ℝ) ≤ explicitResidual c D (3909 / 5000) K t := by
  have hs := explicitResidual_slab_lower c (574071 / 625000) (3909 / 5000)
    K0 42 b t hc (by norm_num) (by norm_num) ht
  exact (le_min hleft hright).trans (hs.trans
    (RHFrontier.Scalars.residual_cap_mono _ _ _ _ _ _ _ hc.le
      (by linarith [ht.1]) hD hK))

theorem residual_08_181 (D K t : ℝ) (hD : (574071 / 625000 : ℝ) ≤ D)
    (hK : K ≤ -(1819 / 2000 : ℝ)) (ht : t ∈ Icc (42 : ℝ) 181) :
    (1 / 1000000 : ℝ) ≤ explicitResidual (4 / 5) D (3909 / 5000) K t := by
  apply from_endpoints (4 / 5) 181 D K (-(1819 / 2000)) t (by norm_num) hD hK ht
  · exact RHFrontier.Scalars.fap_08_taylor_residual _ _ 42 le_rfl
      (by norm_num) (by norm_num [Icc])
  · norm_num [explicitResidual]
    nlinarith [log_08_181_lower]

theorem residual_074_67 (D K t : ℝ) (hD : (574071 / 625000 : ℝ) ≤ D)
    (hK : K ≤ -(37 / 40 : ℝ)) (ht : t ∈ Icc (42 : ℝ) 67) :
    (1 / 1000000 : ℝ) ≤ explicitResidual (37 / 50) D (3909 / 5000) K t := by
  apply from_endpoints (37 / 50) 67 D K (-(37 / 40)) t (by norm_num) hD hK ht
  · exact RHFrontier.Scalars.fap_074_taylor_residual _ _ 42 le_rfl
      (by norm_num) (by norm_num [Icc])
  · norm_num [explicitResidual]
    nlinarith [log_074_67_lower]

theorem residual_075_76 (D K t : ℝ) (hD : (574071 / 625000 : ℝ) ≤ D)
    (hK : K ≤ -(461 / 500 : ℝ)) (ht : t ∈ Icc (42 : ℝ) 76) :
    (1 / 1000000 : ℝ) ≤ explicitResidual (3 / 4) D (3909 / 5000) K t := by
  apply from_endpoints (3 / 4) 76 D K (-(461 / 500)) t (by norm_num) hD hK ht
  · exact RHFrontier.Scalars.fap_075_taylor_residual _ _ 42 le_rfl
      (by norm_num) (by norm_num [Icc])
  · norm_num [explicitResidual]
    nlinarith [log_075_76_lower]

end RHFrontier.CoupledScalars

#print axioms RHFrontier.CoupledScalars.explicit_constant_upper
#print axioms RHFrontier.CoupledScalars.constant_cap_08
#print axioms RHFrontier.CoupledScalars.constant_cap_074
#print axioms RHFrontier.CoupledScalars.constant_cap_075
#print axioms RHFrontier.CoupledScalars.log_08_181_lower
#print axioms RHFrontier.CoupledScalars.log_074_67_lower
#print axioms RHFrontier.CoupledScalars.log_075_76_lower
#print axioms RHFrontier.CoupledScalars.residual_08_181
#print axioms RHFrontier.CoupledScalars.residual_074_67
#print axioms RHFrontier.CoupledScalars.residual_075_76

