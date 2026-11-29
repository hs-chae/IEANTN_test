/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import TaylorIntegral
import PowerLogIntegrals
import ExplicitSignedLogMoment
import ExplicitProfileApplications
import FapMomentSourceFinal
import FapTaylorScalars

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.SignedLog
open RH080Next.Explicit RH080Next.ExplicitProfiles RHFrontier.Moments

theorem two_positive_moment_of_lower (F P : ℝ → ℝ) (v τ : ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hint : IntegrableOn (fun u : ℝ => |F u| * log u) (Ioi 0))
    (hP : IntervalIntegrable (fun u : ℝ => P u * log u) volume 0 τ)
    (hlower : ∀ u ∈ Icc (0 : ℝ) τ, P u ≤ F u)
    (htail : ∀ u : ℝ, 1 < u → |F u| ≤ v / u ^ 2) :
    2 * (∫ u in Ioi (0 : ℝ), |F u| * log u) ≤
      2 * v + 2 * (∫ u in (0 : ℝ)..τ, P u * log u) := by
  let g : ℝ → ℝ := fun u => |F u| * log u
  have h01 : IntegrableOn g (Ioc 0 1) := hint.mono_set (by intro u hu; exact hu.1)
  have h1 : IntegrableOn g (Ioi 1) := hint.mono_set (by
    intro u hu
    have hu' : (1 : ℝ) < u := hu
    exact lt_trans zero_lt_one hu')
  have h0τ : IntervalIntegrable g volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).mpr
      (hint.mono_set (by intro u hu; exact hu.1))
  have hτint : IntervalIntegrable g volume τ 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ1).mpr
      (hint.mono_set (by intro u hu; exact lt_trans hτ hu.1))
  have hc : (∫ u in (0 : ℝ)..τ, g u) ≤ ∫ u in (0 : ℝ)..τ, P u * log u := by
    apply intervalIntegral.integral_mono_on hτ.le h0τ hP
    intro u hu
    by_cases hu0 : u = 0
    · simp [g, hu0]
    · exact mul_le_mul_of_nonpos_right ((hlower u hu).trans (le_abs_self _))
        (Real.log_nonpos hu.1 (hu.2.trans hτ1))
  have hm := intervalIntegral.integral_mono_on hτ1 hτint
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume τ 1)
    (fun u hu => signed_log_middle_pointwise F u (lt_of_lt_of_le hτ hu.1) hu.2)
  have ht := setIntegral_mono_on h1 (integrable_log_div_sq_tail.const_mul v)
    measurableSet_Ioi (fun u hu => signed_log_tail_pointwise F v u hu (htail u hu))
  have hs : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext u
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      by_cases hu : u ≤ 1
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr (lt_of_not_ge hu)
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    rw [disjoint_left]
    intro u hu hv
    exact (not_lt_of_ge hu.2) hv
  have hsplit := setIntegral_union hd measurableSet_Ioi h01 h1
  rw [hs, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hsplit
  rw [← intervalIntegral.integral_add_adjacent_intervals h0τ hτint] at hsplit
  simp only [intervalIntegral.integral_zero] at hm
  rw [integral_const_mul, integral_log_div_sq_tail, mul_one] at ht
  dsimp [g] at hsplit hc hm ht
  linarith

def quarticLower (f0 mu2 mu4 a6 u : ℝ) : ℝ :=
  f0 - 2 * π ^ 2 * mu2 * u ^ 2 + (2 / 3 : ℝ) * π ^ 4 * mu4 * u ^ 4 -
    (4 / 45 : ℝ) * π ^ 6 * a6 * u ^ 6

theorem intervalIntegrable_quartic_log (f0 mu2 mu4 a6 τ : ℝ) :
    IntervalIntegrable (fun u : ℝ => quarticLower f0 mu2 mu4 a6 u * log u)
      volume 0 τ := by
  have h0 := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := τ)).const_mul f0
  have h2 := ((continuous_pow_succ_mul_log 1).intervalIntegrable (μ := volume) 0 τ).const_mul
    (2 * π ^ 2 * mu2)
  have h4 := ((continuous_pow_succ_mul_log 3).intervalIntegrable (μ := volume) 0 τ).const_mul
    ((2 / 3 : ℝ) * π ^ 4 * mu4)
  have h6 := ((continuous_pow_succ_mul_log 5).intervalIntegrable (μ := volume) 0 τ).const_mul
    ((4 / 45 : ℝ) * π ^ 6 * a6)
  convert ((h0.sub h2).add h4).sub h6 using 1
  funext u
  dsimp [quarticLower]
  ring

theorem integral_quartic_log_half (f0 mu2 mu4 a6 : ℝ) :
    2 * (∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticLower f0 mu2 mu4 a6 u * log u) =
      RHFrontier.Scalars.halfTaylorSignedUpper f0 0 mu2 mu4 a6 := by
  have hlog := intervalIntegral.intervalIntegrable_log' (a := 0) (b := (1 / 2 : ℝ))
  have h2 := (continuous_pow_succ_mul_log 1).intervalIntegrable (μ := volume) 0 (1 / 2 : ℝ)
  have h4 := (continuous_pow_succ_mul_log 3).intervalIntegrable (μ := volume) 0 (1 / 2 : ℝ)
  have h6 := (continuous_pow_succ_mul_log 5).intervalIntegrable (μ := volume) 0 (1 / 2 : ℝ)
  have heq : (fun u : ℝ => quarticLower f0 mu2 mu4 a6 u * log u) =
      (fun u : ℝ => f0 * log u - (2 * π ^ 2 * mu2) * (u ^ 2 * log u) +
        ((2 / 3 : ℝ) * π ^ 4 * mu4) * (u ^ 4 * log u) -
          ((4 / 45 : ℝ) * π ^ 6 * a6) * (u ^ 6 * log u)) := by
    funext u
    dsimp [quarticLower]
    ring
  rw [heq, intervalIntegral.integral_sub
    (((hlog.const_mul f0).sub (h2.const_mul _)).add (h4.const_mul _))
    (h6.const_mul _)]
  rw [intervalIntegral.integral_add ((hlog.const_mul f0).sub (h2.const_mul _))
    (h4.const_mul _)]
  rw [intervalIntegral.integral_sub (hlog.const_mul f0) (h2.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  have hi2 := integral_pow_succ_mul_log_from_zero 1 (1 / 2 : ℝ) (by norm_num)
  have hi4 := integral_pow_succ_mul_log_from_zero 3 (1 / 2 : ℝ) (by norm_num)
  have hi6 := integral_pow_succ_mul_log_from_zero 5 (1 / 2 : ℝ) (by norm_num)
  norm_num only [Nat.reduceAdd] at hi2 hi4 hi6
  rw [hi2, hi4, hi6, integral_log]
  rw [show log (1 / 2 : ℝ) = -log 2 by rw [log_div one_ne_zero (by norm_num)]; simp]
  simp only [zero_mul, sub_zero, add_zero]
  dsimp [RHFrontier.Scalars.halfTaylorSignedUpper]
  ring

theorem signed_log_moment_of_lower (F P : ℝ → ℝ) (v τ : ℝ)
    (heven : Function.Even F) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hint : IntegrableOn (fun u : ℝ => |F u| * log u) (Ioi 0))
    (hP : IntervalIntegrable (fun u : ℝ => P u * log u) volume 0 τ)
    (hlower : ∀ u ∈ Icc (0 : ℝ) τ, P u ≤ F u)
    (htail : ∀ u : ℝ, 1 < u → |F u| ≤ v / u ^ 2) :
    (∫ u : ℝ, |F u| * log |u|) ≤
      2 * v + 2 * (∫ u in (0 : ℝ)..τ, P u * log u) := by
  have heq : (fun u : ℝ => |F u| * log |u|) =
      (fun u : ℝ => |F (|u|)| * log |u|) := by
    funext u
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg (lt_of_not_ge hu), heven u]
  rw [heq, integral_comp_abs (f := fun u : ℝ => |F u| * log u)]
  exact two_positive_moment_of_lower F P v τ hτ hτ1 hint hP hlower htail

theorem signed_log_affine_quartic_le (nodes : List ℚ) (m : ℕ)
    (hlen : 2 ≤ nodes.length) (hm : 0 < m)
    (hlast : node nodes (nodes.length - 1) = 0) :
    (∫ u : ℝ, |inverseCosine (affineSpectrum nodes m) u| * log |u|) ≤
      RHFrontier.Scalars.halfTaylorSignedUpper (nodalF0 nodes m) (nodalV1 nodes m)
        (∫ v : ℝ, v ^ 2 * affineSpectrum nodes m v)
        (∫ v : ℝ, v ^ 4 * affineSpectrum nodes m v)
        (∫ v : ℝ, v ^ 6 * |affineSpectrum nodes m v|) := by
  let W := affineSpectrum nodes m
  let F := inverseCosine W
  let mu2 := ∫ v : ℝ, v ^ 2 * W v
  let mu4 := ∫ v : ℝ, v ^ 4 * W v
  let a6 := ∫ v : ℝ, v ^ 6 * |W v|
  have hi := integrable_affineSpectrum nodes m hlen hm
  have hlower (u : ℝ) : quarticLower (nodalF0 nodes m) mu2 mu4 a6 u ≤ F u := by
    have h := RHFrontier.Taylor.integral_cos_quartic_lower W u hi
      (integrable_pow_mul_affineSpectrum 2 nodes m hm)
      (integrable_pow_mul_affineSpectrum 4 nodes m hm)
      (integrable_six_abs_affineSpectrum nodes m hm)
    rw [integral_affineSpectrum nodes m hm] at h
    exact h
  have htail (u : ℝ) (hu : 1 < u) : |F u| ≤ (nodalV1 nodes m / (4 * π ^ 2)) / u ^ 2 := by
    have h := inverseCosine_affineSpectrum_variation_bound nodes m hlen hm hlast u
      (by linarith)
    convert h using 1
    field_simp
  have hint := integrableOn_signed_log_of_continuous_tail F
    (continuous_inverseCosine W hi) (nodalV1 nodes m / (4 * π ^ 2)) htail
  have h := signed_log_moment_of_lower F (quarticLower (nodalF0 nodes m) mu2 mu4 a6)
    (nodalV1 nodes m / (4 * π ^ 2)) (1 / 2) (inverseCosine_even W)
    (by norm_num) (by norm_num) hint
    (intervalIntegrable_quartic_log _ _ _ _ _) (fun u hu => hlower u) htail
  rw [integral_quartic_log_half] at h
  dsimp [RHFrontier.Scalars.halfTaylorSignedUpper] at h ⊢
  dsimp [F, W, mu2, mu4, a6] at h
  convert h using 1
  field_simp
  ring

theorem fap_source_signed_log_cap :
    (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤
      -(2303 / 2000 : ℝ) := by
  have hlen : 2 ≤ fapNodes.length := by rw [RH080Next.FapPV.Data.affineNodes_length]; norm_num
  have hlast : node fapNodes (fapNodes.length - 1) = 0 := by
    rw [RH080Next.FapPV.Data.affineNodes_length]
    norm_num only [Nat.reduceSub]
    unfold node fapNodes RH080Next.FapPV.Data.affineNodes
    rw [← RH080Next.FapPV.Data.nodes_length]
    rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    norm_num
  obtain ⟨hF, hA, hV0, hV1, hmu, hJ, hH, hW⟩ := fap_source_finite_caps
  obtain ⟨h2, h4, h6⟩ := RHFrontier.FapMomentPV.source_first_rational_caps
  have h2' : (∫ v : ℝ, v ^ 2 * affineSpectrum fapNodes 80 v) ≤ (241 / 1000 : ℝ) := by
    rw [integral_sq_affineSpectrum_eq_qFullMoment fapNodes 80 hlen (by norm_num) hlast]
    have hr := (Rat.cast_le (K := ℝ)).mpr h2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr
    exact hr
  have h4' : (1 / 8 : ℝ) ≤ ∫ v : ℝ, v ^ 4 * affineSpectrum fapNodes 80 v := by
    rw [integral_four_affineSpectrum_eq_qFullMoment fapNodes 80 hlen (by norm_num) hlast]
    have hr := (Rat.cast_le (K := ℝ)).mpr h4
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr
    exact hr
  have h6' : (∫ v : ℝ, v ^ 6 * |affineSpectrum fapNodes 80 v|) ≤ (3 / 25 : ℝ) := by
    exact (integral_six_abs_affineSpectrum_le_qAbsoluteMomentUpper fapNodes 80 hlen
      (by norm_num) hlast).trans (by
        have hr := (Rat.cast_le (K := ℝ)).mpr h6
        norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr
        exact hr)
  exact (signed_log_affine_quartic_le fapNodes 80 hlen (by norm_num) hlast).trans
    (RHFrontier.Scalars.half_taylor_signed_upper _ _ _ _ _ hF hV1 h2' h4' h6')

#print axioms two_positive_moment_of_lower
#print axioms intervalIntegrable_quartic_log
#print axioms integral_quartic_log_half
#print axioms signed_log_moment_of_lower
#print axioms signed_log_affine_quartic_le
#print axioms fap_source_signed_log_cap
end RHFrontier.SignedLog
