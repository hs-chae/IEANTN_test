/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant C19; research integration
-/
import ExplicitNormSourceBridge
import Mathlib.Analysis.Fourier.PoissonSummation

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Real Filter MeasureTheory Set Asymptotics ContinuousMap TopologicalSpace
open scoped FourierTransform Topology
open RH080Next.Explicit

namespace RHFrontier.BRNorm

private def unitTest (a : List ℚ) (x : ℝ) : ℝ :=
  inverseCosine (affineSpectrum a 1) x

private theorem unit_cont (a : List ℚ) (h : 2 ≤ a.length) : Continuous (unitTest a) :=
  continuous_inverseCosine _ (integrable_affineSpectrum a 1 h (by decide))

private theorem unit_decay (a : List ℚ) (h : 2 ≤ a.length) (hlast : node a (a.length-1) = 0) :
    (fun x : ℝ => (unitTest a x : ℂ)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  refine IsBigO.of_bound (nodalV1 a 1/(4*π^2)) ?_
  refine hasBasis_cocompact.eventually_iff.mpr ⟨{0},isCompact_singleton,?_⟩
  intro x hx
  have hx' : x ≠ 0 := by simpa using hx
  have h := inverseCosine_affineSpectrum_variation_bound a 1 h (by decide) hlast x hx'
  change |unitTest a x| ≤ _ at h
  rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg (abs_nonneg _)]
  simp only [Real.rpow_two, sq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))]
  convert h using 1
  field_simp [Real.pi_ne_zero,hx']

private theorem sinc_sq_tsum (x : ℝ) : ∑' n : ℤ, Real.sinc (π*(x+n))^2 = 1 := by
  let a : List ℚ := [1,0]
  have hlen : 2 ≤ a.length := by decide
  have hlast : node a (a.length-1) = 0 := by norm_num [a,node,List.getD]
  have hW : affineSpectrum a 1 = hat := by
    funext v
    norm_num [a, affineSpectrum, node, List.getD]
  have hp (v : ℝ) : nodalPolynomial a v = 1 := by
    norm_num [nodalPolynomial, a, node, List.getD]
  have hsinc (v : ℝ) : unitTest a v = Real.sinc (π*v)^2 := by
    rw [unitTest, inverseCosine_affineSpectrum_sinc a 1 (by decide)]
    norm_num [hp]
  have hF := fourier_affine_inverse_eq_window a 1 hlen (by decide) hlast
  change 𝓕 (fun v => (unitTest a v:ℂ)) = _ at hF
  rw [hW] at hF
  have hsupp {n : ℤ} (hn : n ≠ 0) : hat (n:ℝ) = 0 := by
    have h : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    unfold hat
    exact max_eq_left (by linarith)
  have hsum : Summable (fun n : ℤ => 𝓕 (fun v => (unitTest a v:ℂ)) n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    rw [hF]
    change (hat (n:ℝ):ℂ) = 0
    rw [hsupp hn, Complex.ofReal_zero]
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (Complex.continuous_ofReal.comp (unit_cont a hlen)) (by norm_num)
    (unit_decay a hlen hlast) hsum x
  have hR : (∑' n : ℤ, 𝓕 (fun v => (unitTest a v:ℂ)) n * fourier n (x : UnitAddCircle)) = 1 := by
    rw [hF, tsum_eq_single 0]
    · norm_num [hat, fourier_zero]
    · intro n hn
      change (hat (n:ℝ):ℂ) * _ = 0
      rw [hsupp hn, Complex.ofReal_zero, zero_mul]
  change (∑' n : ℤ, (unitTest a (x+n):ℂ)) =
    ∑' n : ℤ, 𝓕 (fun v => (unitTest a v:ℂ)) n * fourier n (x : UnitAddCircle) at hP
  rw [hR] at hP
  simp_rw [hsinc] at hP
  exact Complex.ofReal_inj.mp (by rw [Complex.ofReal_tsum]; simpa using hP)

private theorem polynomial_int_shift (a : List ℚ) (x : ℝ) (n : ℤ) :
    nodalPolynomial a (x+n) = nodalPolynomial a x := by
  unfold nodalPolynomial
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  rw [show 2*π*(j:ℝ)*(x+n) = 2*π*(j:ℝ)*x+(((j:ℤ)*n:ℤ):ℝ)*(2*π) by push_cast; ring]
  exact cos_add_int_mul_two_pi _ _

/-- The unit-mesh absolute norm identity from generic Poisson summation.
Only published / supplied general Fourier and integration theorems are used;
the BR norm identity is not an input to this proof. -/
theorem unit_norm_identity (a : List ℚ) (hlen : 2 ≤ a.length)
    (hlast : node a (a.length-1) = 0) :
    (∫ x : ℝ, |unitTest a x|) = ∫ x in (0:ℝ)..1, |nodalPolynomial a x| := by
  let f : C(ℝ, ℂ) :=
    ⟨fun x => ((|unitTest a x|:ℝ):ℂ), Complex.continuous_ofReal.comp (unit_cont a hlen).abs⟩
  have hh : (f : ℝ → ℂ) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    obtain ⟨C,_,hC⟩ := (unit_decay a hlen hlast).exists_pos
    refine IsBigO.of_bound C ?_
    filter_upwards [hC.bound] with x hx
    change ‖((|unitTest a x|:ℝ):ℂ)‖ ≤ _
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_abs] using hx
  have hs (K : Compacts ℝ) : Summable fun n : ℤ => ‖(f.comp (ContinuousMap.addRight n)).restrict K‖ :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num))
      ((isBigO_norm_restrict_cocompact f (by norm_num) hh K).comp_tendsto Int.tendsto_coe_cofinite)
  have hp (x : ℝ) : (∑' n : ℤ, f (x+n)) = ((|nodalPolynomial a x|:ℝ):ℂ) := by
    have h (v : ℝ) : |unitTest a v| = |nodalPolynomial a v| * Real.sinc (π*v)^2 := by
      rw [unitTest, inverseCosine_affineSpectrum_sinc a 1 (by decide)]
      simp only [Nat.cast_one, div_one, one_mul, abs_mul]
      rw [abs_of_nonneg (sq_nonneg (Real.sinc (π*v))), mul_comm]
    change (∑' n : ℤ, ((|unitTest a (x+n)|:ℝ):ℂ)) = _
    rw [←Complex.ofReal_tsum]
    apply Complex.ofReal_inj.mpr
    simp_rw [h, polynomial_int_shift a x]
    rw [tsum_mul_left, sinc_sq_tsum, mul_one]
  have H := Real.fourierCoeff_tsum_comp_add hs 0
  rw [fourierCoeff_eq_intervalIntegral _ 0 (0:ℝ), Real.fourier_real_eq_integral_exp_smul] at H
  have h1 : (1 / (1:ℝ)) • (∫ x in (0:ℝ)..(0+1), fourier (-0) (x : UnitAddCircle) •
        (f.periodic_tsum_comp_add_zsmul 1).lift (x:UnitAddCircle)) =
        (∫ x in (0:ℝ)..1, ((|nodalPolynomial a x|:ℝ):ℂ)) := by
    simp only [div_one, one_smul, zero_add, neg_zero, fourier_zero, Function.Periodic.lift_coe,
      zsmul_one]
    congr 1 with x
    rw [←ContinuousMap.tsum_apply (summable_of_locally_summable_norm hs)]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_addRight]
    exact hp x
  rw [h1] at H
  simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at H
  change (∫ x in (0:ℝ)..1, ((|nodalPolynomial a x|:ℝ):ℂ)) = ∫ x, ((|unitTest a x|:ℝ):ℂ) at H
  rw [intervalIntegral.integral_ofReal, integral_complex_ofReal] at H
  exact (Complex.ofReal_inj.mp H).symm

theorem prove_BR_norm : SourceBRFourierNormFive := by
  intro a m hm hlen hlast
  rw [affine_inverse_norm_mesh_invariant a m 1 hm (by decide)]
  exact unit_norm_identity a (by rw [hlen]; omega) (by rw [hlen,Nat.add_sub_cancel]; exact hlast)


#print axioms RHFrontier.BRNorm.prove_BR_norm
end RHFrontier.BRNorm
