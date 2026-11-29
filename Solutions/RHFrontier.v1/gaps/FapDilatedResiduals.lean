/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FapCoupledResiduals
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set
namespace RHFrontier.DilatedScalars
open RH080Next.Explicit

theorem constant_cap_08 (c J H S : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ (4 / 5 : ℝ))
    (hJ : J ≤ (20371547 / 1000000000 : ℝ))
    (hH : H ≤ (57139 / 500000 : ℝ)) (hS : S ≤ -(241 / 200 : ℝ)) :
    explicitConstant c J H S 16 ≤ -(1859 / 2000 : ℝ) := by
  have hOld := RHFrontier.CoupledScalars.constant_cap_08 c J H (-(237/200))
    hc0 hc hJ hH le_rfl
  unfold explicitConstant at hOld ⊢
  linarith

private def finiteExpUpper (x : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)) +
    x ^ n * ((n + 1 : ℕ) : ℝ) / ((n.factorial : ℝ) * n)

private theorem exp_le_upper (x : ℝ) (n : ℕ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hn : 0 < n) : exp x ≤ finiteExpUpper x n := by
  simpa only [finiteExpUpper, Nat.cast_add, Nat.cast_one] using Real.exp_bound' hx hx1 hn

theorem log_08_182_lower : (857 / 200 : ℝ) ≤ log (364 / 5 : ℝ) := by
  have hf := exp_le_upper (57 / 200) 6 (by norm_num) (by norm_num) (by norm_num)
  have hm := mul_le_mul (RHFrontier.Scalars.exp_nat_upper 4) hf (exp_pos _).le
    (by positivity : (0 : ℝ) ≤ (27183 / 10000 : ℝ) ^ 4)
  have heq : exp 4 * exp (57 / 200) = exp (857 / 200 : ℝ) := by
    rw [← exp_add]; norm_num
  simp only [Nat.cast_ofNat] at hm
  rw [heq] at hm
  have hr : (27183 / 10000 : ℝ) ^ 4 * finiteExpUpper (57 / 200) 6 ≤ (364 / 5 : ℝ) := by
    norm_num [finiteExpUpper, Finset.sum_range_succ]
  exact (le_log_iff_exp_le (by norm_num)).mpr (hm.trans hr)

theorem residual_08_182 (D K t : ℝ) (hD : (574071 / 625000 : ℝ) ≤ D)
    (hK : K ≤ -(1859 / 2000 : ℝ)) (ht : t ∈ Icc (42 : ℝ) 182) :
    (1 / 1000000 : ℝ) ≤ explicitResidual (4 / 5) D (3909 / 5000) K t := by
  have hleft : (1 / 1000000 : ℝ) ≤
      explicitResidual (4/5) (574071/625000) (3909/5000) (-(1859/2000)) 42 :=
    RHFrontier.Scalars.fap_08_taylor_residual _ _ 42 le_rfl
      (by norm_num) (by norm_num [Icc])
  have hright : (1 / 1000000 : ℝ) ≤
      explicitResidual (4/5) (574071/625000) (3909/5000) (-(1859/2000)) 182 := by
    norm_num [explicitResidual]
    nlinarith [log_08_182_lower]
  have hs := explicitResidual_slab_lower (4/5) (574071/625000) (3909/5000)
    (-(1859/2000)) 42 182 t (by norm_num) (by norm_num) (by norm_num) ht
  exact (le_min hleft hright).trans (hs.trans
    (RHFrontier.Scalars.residual_cap_mono _ _ _ _ _ _ _ (by norm_num)
      (by linarith [ht.1]) hD hK))

end RHFrontier.DilatedScalars

#print axioms RHFrontier.DilatedScalars.constant_cap_08
#print axioms RHFrontier.DilatedScalars.log_08_182_lower
#print axioms RHFrontier.DilatedScalars.residual_08_182
