/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import Mathlib
import ExplicitCMSQCalculus
set_option autoImplicit false
noncomputable section
/-! A bounded outside-CMS research component. The finite L2/actual local zero
count theorems below do not assert an infinite zero-sum variance estimate or a
new prime-gap result. No new analytic/source assumption is installed. -/

open Finset
namespace RHFrontier.FiniteL2

/-- Finite Schur bound, for a symmetric nonnegative Gram majorant. This is
an algebraic L2 ingredient, with no asserted prime-window variance bound. -/
theorem schur_quadratic {ι : Type*} [Fintype ι] (a : ι → ℝ) (K : ι → ι → ℝ)
    (R : ℝ) (hK : ∀ i j, 0 ≤ K i j) (hSym : ∀ i j, K i j = K j i)
    (hRow : ∀ i, ∑ j, K i j ≤ R) :
    (∑ i, ∑ j, a i * a j * K i j) ≤ R * ∑ i, (a i)^2 := by
  have hDouble : 2 * (∑ i, ∑ j, a i * a j * K i j) ≤
      ∑ i, ∑ j, ((a i)^2 + (a j)^2) * K i j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    nlinarith [mul_nonneg (sq_nonneg (a i - a j)) (hK i j)]
  have hFirst : (∑ i, ∑ j, (a i)^2 * K i j) =
      ∑ i, (a i)^2 * ∑ j, K i j := by
    simp_rw [Finset.mul_sum]
  have hSecond : (∑ i, ∑ j, (a j)^2 * K i j) =
      ∑ i, (a i)^2 * ∑ j, K i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hSym j i]
  have hSplit : (∑ i, ∑ j, ((a i)^2 + (a j)^2) * K i j) =
      2 * ∑ i, (a i)^2 * ∑ j, K i j := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hFirst, hSecond]
    ring
  have hRows : (∑ i, (a i)^2 * ∑ j, K i j) ≤ R * ∑ i, (a i)^2 := by
    calc
      _ ≤ ∑ i, (a i)^2 * R := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hRow i) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  rw [hSplit] at hDouble
  linarith

end RHFrontier.FiniteL2

open Real MeasureTheory
namespace RHFrontier.FiniteL2

theorem integral_square_sum_le {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (a : ι → ℝ) (K : ι → ι → ℝ) (R u v : ℝ)
    (hf : ∀ i, Continuous (f i))
    (hK : ∀ i j, 0 ≤ K i j) (hSym : ∀ i j, K i j = K j i)
    (hRow : ∀ i, ∑ j, K i j ≤ R)
    (hGram : ∀ i j, |∫ t in u..v, f i t * f j t| ≤ K i j) :
    (∫ t in u..v, (∑ i, a i * f i t)^2) ≤ R * ∑ i, (a i)^2 := by
  have hCont (i j : ι) : Continuous (fun t => f i t * f j t) := (hf i).mul (hf j)
  have hPair (i j : ι) : Continuous (fun t => (a i * a j) * (f i t * f j t)) :=
    continuous_const.mul (hCont i j)
  have hEq : (fun t => (∑ i, a i * f i t)^2) =
      (fun t => ∑ i, ∑ j, (a i * a j) * (f i t * f j t)) := by
    funext t
    rw [pow_two, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hIntegral : (∫ t in u..v, (∑ i, a i * f i t)^2) =
      ∑ i, ∑ j, (a i * a j) * (∫ t in u..v, f i t * f j t) := by
    rw [hEq, intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [intervalIntegral.integral_const_mul]
      · intro j hj
        exact (hPair i j).intervalIntegrable _ _
    · intro i hi
      exact (continuous_finset_sum _ fun j _ => hPair i j).intervalIntegrable _ _
  rw [hIntegral]
  calc
    _ ≤ ∑ i, ∑ j, |a i| * |a j| * K i j := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ |(a i * a j) * (∫ t in u..v, f i t * f j t)| := le_abs_self _
        _ = |a i| * |a j| * |∫ t in u..v, f i t * f j t| := by rw [abs_mul, abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hGram i j)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ _ := by simpa only [sq_abs] using schur_quadratic (fun i => |a i|) K R hK hSym hRow

end RHFrontier.FiniteL2

open Real MeasureTheory
namespace RHFrontier.FiniteL2

theorem integral_cos_frequency_bound (ω u v : ℝ) (hω : ω ≠ 0) :
    |∫ t in u..v, cos (ω*t)| ≤ 2 / |ω| := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => cos x) hω, integral_cos]
  simp only [smul_eq_mul, abs_mul, abs_inv]
  have hsin : |sin (ω*v) - sin (ω*u)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [neg_one_le_sin (ω*v), sin_le_one (ω*v),
      neg_one_le_sin (ω*u), sin_le_one (ω*u)]
  calc
    _ ≤ |ω|⁻¹ * 2 := mul_le_mul_of_nonneg_left hsin (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by ring

theorem integral_cos_product_length (ω η u v : ℝ) (huv : u ≤ v) :
    |∫ t in u..v, cos (ω*t) * cos (η*t)| ≤ v-u := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := v) (C := (1:ℝ))
    (f := fun t => cos (ω*t) * cos (η*t)) (fun t _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_cos_le_one _) (abs_cos_le_one _)
        (abs_nonneg _) (by norm_num)).trans (by norm_num))
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr huv)] using h

theorem integral_cos_product_spacing (ω η u v : ℝ) (hω : 0 ≤ ω) (hη : 0 ≤ η)
    (hne : ω ≠ η) :
    |∫ t in u..v, cos (ω*t) * cos (η*t)| ≤ 2 / |ω-η| := by
  have hd : ω-η ≠ 0 := sub_ne_zero.mpr hne
  have hs : ω+η ≠ 0 := by
    intro heq
    apply hne
    linarith
  have hden : |ω-η| ≤ |ω+η| := by
    rw [abs_of_nonneg (add_nonneg hω hη), abs_le]
    constructor <;> linarith
  have hsmall := integral_cos_frequency_bound (ω-η) u v hd
  have hlarge := (integral_cos_frequency_bound (ω+η) u v hs).trans
    (div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr hd) hden)
  have hEq : (fun t => cos (ω*t) * cos (η*t)) =
      (fun t => (cos ((ω-η)*t) + cos ((ω+η)*t))/2) := by
    funext t
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  have hcont (a : ℝ) : Continuous (fun t => cos (a*t)) :=
    continuous_cos.comp (continuous_const.mul continuous_id)
  rw [hEq, intervalIntegral.integral_div,
    intervalIntegral.integral_add ((hcont _).intervalIntegrable _ _)
      ((hcont _).intervalIntegrable _ _), abs_div]
  norm_num only [abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  apply (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans
  nlinarith

end RHFrontier.FiniteL2

open Real MeasureTheory
namespace RHFrontier.FiniteL2

def cosineMajorant (L ω η : ℝ) : ℝ :=
  @ite ℝ (ω = η) (Classical.propDecidable _) L (min L (2 / |ω-η|))

theorem cosine_majorant_nonneg (L ω η : ℝ) (hL : 0 ≤ L) :
    0 ≤ cosineMajorant L ω η := by
  classical
  by_cases h : ω = η
  · simpa only [cosineMajorant, if_pos h] using hL
  · simp only [cosineMajorant, if_neg h]
    exact le_min hL (div_nonneg (by norm_num) (abs_nonneg _))

theorem cosine_majorant_symmetric (L ω η : ℝ) :
    cosineMajorant L ω η = cosineMajorant L η ω := by
  classical
  by_cases h : ω = η
  · subst η; rfl
  · simp only [cosineMajorant, if_neg h, if_neg (Ne.symm h), abs_sub_comm]

theorem cosine_majorant_gram (ω η u v : ℝ) (hω : 0 ≤ ω) (hη : 0 ≤ η)
    (huv : u ≤ v) :
    |∫ t in u..v, cos (ω*t) * cos (η*t)| ≤ cosineMajorant (v-u) ω η := by
  classical
  by_cases h : ω = η
  · simpa only [cosineMajorant, if_pos h] using integral_cos_product_length ω η u v huv
  · simp only [cosineMajorant, if_neg h]
    exact le_min (integral_cos_product_length ω η u v huv)
      (integral_cos_product_spacing ω η u v hω hη h)

/-- Exact finite cosine-sum L2 consumer. The only remaining matrix input is an
explicit row sum of the displayed spacing/length majorant; no independent Gram
or variance bound is assumed. This does not assert that zeta-zero rows have a
specified numerical bound. -/
theorem finite_cosine_square_integral_le {ι : Type*} [Fintype ι]
    (γ a : ι → ℝ) (R u v : ℝ) (hγ : ∀ i, 0 ≤ γ i) (huv : u ≤ v)
    (hRow : ∀ i, ∑ j, cosineMajorant (v-u) (γ i) (γ j) ≤ R) :
    (∫ t in u..v, (∑ i, a i * cos (γ i*t))^2) ≤ R * ∑ i, (a i)^2 := by
  apply integral_square_sum_le (fun i t => cos (γ i*t)) a
    (fun i j => cosineMajorant (v-u) (γ i) (γ j)) R u v
  · intro i
    exact continuous_cos.comp (continuous_const.mul continuous_id)
  · intro i j
    exact cosine_majorant_nonneg _ _ _ (sub_nonneg.mpr huv)
  · intro i j
    exact cosine_majorant_symmetric _ _ _
  · exact hRow
  · intro i j
    exact cosine_majorant_gram _ _ _ _ (hγ i) (hγ j) huv

end RHFrontier.FiniteL2

open Real MeasureTheory
namespace RHFrontier.FiniteL2

/-- Exact multiplicity-aware finite ordinate Gram consumer. Multiplicities are
expanded as finite indices, rather than replacing multiplicity by its square
or assuming simplicity of zeta zeros. -/
theorem finite_multiplicity_cosine_l2 {ι : Type*} [Fintype ι]
    (γ a : ι → ℝ) (m : ι → ℕ) (R u v : ℝ) (hγ : ∀ i, 0 ≤ γ i) (huv : u ≤ v)
    (hRow : ∀ i, ∑ j, (m j : ℝ) * cosineMajorant (v-u) (γ i) (γ j) ≤ R) :
    (∫ t in u..v, (∑ i, (m i : ℝ) * a i * cos (γ i*t))^2) ≤
      R * ∑ i, (m i : ℝ) * (a i)^2 := by
  classical
  have hExpandedRow : ∀ i : Sigma (fun i => Fin (m i)),
      ∑ j : Sigma (fun i => Fin (m i)), cosineMajorant (v-u) (γ i.1) (γ j.1) ≤ R := by
    intro i
    simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using hRow i.1
  have h := finite_cosine_square_integral_le
    (fun i : Sigma (fun i => Fin (m i)) => γ i.1)
    (fun i : Sigma (fun i => Fin (m i)) => a i.1) R u v
    (fun i => hγ i.1) huv hExpandedRow
  simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc] using h

end RHFrontier.FiniteL2

open Real Set MeasureTheory
namespace RHFrontier.FiniteL2
open RH080Next.Explicit RH080Next.Explicit.ZeroSummation

theorem cms_density_upper (x B : ℝ) (hx : 0 < x) (hxB : x ≤ B) (hB : 1 ≤ B) :
    qDensity x ≤ (4/25:ℝ) * log B := by
  have hB0 : 0 ≤ log B := log_nonneg hB
  have hpi : (25/8:ℝ) ≤ π := by linarith [pi_gt_d4]
  have hden : (0:ℝ) < 2*π := by positivity
  have hArg : x/(2*π) ≤ B := by
    apply (div_le_iff₀ hden).mpr
    have hx0 : 0 ≤ x := hx.le
    nlinarith [pi_gt_three]
  have hlog := log_le_log (div_pos hx hden) hArg
  have h1 := div_le_div_of_nonneg_right hlog hden.le
  have h2 : log B/(2*π) ≤ (4/25:ℝ)*log B := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpi hB0]
  exact h1.trans h2

/-- A genuine actual-zeta local count consequence of the existing CMS source
input. Endpoints are N(B)-N(A), hence ordinates in (A,B], with multiplicity. -/
theorem cms_local_zero_count (hCount : SourceCMSZeroCounting) (A B : ℝ)
    (hA : exp 1 ≤ A) (hAB : A ≤ B) (hLen : B-A ≤ 1) :
    cmsPositiveZeroCount B - cmsPositiveZeroCount A ≤ (23/50:ℝ)*log B + 6 := by
  have hExp : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := hApos.trans_le hAB
  have hB1 : 1 ≤ B := by linarith
  have hLogB : 0 ≤ log B := log_nonneg hB1
  have hSmooth : cmsQ B-cmsQ A ≤ (4/25:ℝ)*log B := by
    rcases hAB.eq_or_lt with heq | hlt
    · subst B
      simp only [sub_self]
      positivity
    · obtain ⟨x,hx,hSlope⟩ := exists_hasDerivAt_eq_slope cmsQ qDensity hlt
        (q_continuousOn A B hApos)
        (fun x hx => cmsQ_hasDerivAt x (by linarith [hx.1]))
      have hD := cms_density_upper x B (by linarith [hx.1]) hx.2.le hB1
      rw [hSlope] at hD
      have hQ := (div_le_iff₀ (sub_pos.mpr hlt)).mp hD
      exact hQ.trans (by nlinarith [mul_le_mul_of_nonneg_left hLen hLogB])
  have hRema := (hCount.2.2 A hA)
  have hRemb := (hCount.2.2 B (hA.trans hAB))
  rw [abs_le] at hRema hRemb
  have hLog := log_le_log hApos hAB
  unfold cmsCountRemainder at hRema hRemb
  linarith

end RHFrontier.FiniteL2

open Real Set MeasureTheory
namespace RHFrontier.FiniteL2
open RH080Next.Explicit

/-- A finite subset of the actual nontrivial zeta zeros inherits the local
right-closed count bound, with its original nonnegative multiplicities. -/
theorem cms_finite_positive_bin (hCount : SourceCMSZeroCounting)
    (s : Finset CMSZeroIndex) (A B : ℝ) (hA : exp 1 ≤ A) (hAB : A ≤ B)
    (hLen : B-A ≤ 1) (hs : ∀ ρ ∈ s, A < (ρ:ℂ).im ∧ (ρ:ℂ).im ≤ B) :
    ∑ ρ ∈ s, cmsMultiplicity ρ ≤ (23/50:ℝ)*log B+6 := by
  classical
  have hMono (ρ : CMSZeroIndex) : cmsCountFamily A ρ ≤ cmsCountFamily B ρ := by
    unfold cmsCountFamily
    split_ifs with ha hb hb
    · rfl
    · exact False.elim (hb ⟨ha.1,ha.2.trans hAB⟩)
    · exact abs_nonneg _
    · rfl
  have hsum : Summable (fun ρ => cmsCountFamily B ρ-cmsCountFamily A ρ) :=
    (hCount.1 B).sub (hCount.1 A)
  have hle := hsum.sum_le_tsum s (fun ρ _ => sub_nonneg.mpr (hMono ρ))
  have hApos : 0 < A := (exp_pos 1).trans_le hA
  have hEq : (∑ ρ ∈ s, cmsMultiplicity ρ) =
      ∑ ρ ∈ s, (cmsCountFamily B ρ-cmsCountFamily A ρ) := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨hlo,hhi⟩ := hs ρ hρ
    have hpos : 0 < (ρ:ℂ).im := hApos.trans hlo
    have hnot : ¬(0 < (ρ:ℂ).im ∧ (ρ:ℂ).im ≤ A) := by
      rintro ⟨_,ha⟩
      linarith
    have hyes : 0 < (ρ:ℂ).im ∧ (ρ:ℂ).im ≤ B := ⟨hpos,hhi⟩
    simp only [cmsCountFamily, if_pos hyes, if_neg hnot, sub_zero]
  rw [hEq]
  apply hle.trans
  rw [(hCount.1 B).tsum_sub (hCount.1 A)]
  exact cms_local_zero_count hCount A B hA hAB hLen

end RHFrontier.FiniteL2

#print axioms RHFrontier.FiniteL2.schur_quadratic
#print axioms RHFrontier.FiniteL2.integral_square_sum_le
#print axioms RHFrontier.FiniteL2.integral_cos_frequency_bound
#print axioms RHFrontier.FiniteL2.integral_cos_product_length
#print axioms RHFrontier.FiniteL2.integral_cos_product_spacing
#print axioms RHFrontier.FiniteL2.cosine_majorant_nonneg
#print axioms RHFrontier.FiniteL2.cosine_majorant_symmetric
#print axioms RHFrontier.FiniteL2.cosine_majorant_gram
#print axioms RHFrontier.FiniteL2.finite_cosine_square_integral_le
#print axioms RHFrontier.FiniteL2.finite_multiplicity_cosine_l2
#print axioms RHFrontier.FiniteL2.cms_density_upper
#print axioms RHFrontier.FiniteL2.cms_local_zero_count
#print axioms RHFrontier.FiniteL2.cms_finite_positive_bin
