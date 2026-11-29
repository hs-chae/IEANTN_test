/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import LogNormCouplingAffine
import FapCoupledScalars

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.NormCoupling
open RH080Next.Explicit RH080Next.ExplicitProfiles RHFrontier.Moments

/-- The three actual C-produced moment bounds and the independently computed
total norm jointly improve the original witness's signed-log budget. -/
theorem fap_source_norm_coupled_cap
    (hNorm : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u|) ≤
      (3909 / 5000 : ℝ)) :
    (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤
      -(237 / 200 : ℝ) := by
  have hlen : 2 ≤ fapNodes.length := by
    rw [RH080Next.FapPV.Data.affineNodes_length]
    norm_num
  have hlast : node fapNodes (fapNodes.length - 1) = 0 := by
    rw [RH080Next.FapPV.Data.affineNodes_length]
    norm_num only [Nat.reduceSub]
    unfold node fapNodes RH080Next.FapPV.Data.affineNodes
    rw [← RH080Next.FapPV.Data.nodes_length]
    rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    norm_num
  obtain ⟨hF, hA, hV0, hV1, hmu, hJ, hH, hW⟩ := fap_source_finite_caps
  obtain ⟨h2, h4, h6⟩ := RHFrontier.FapMomentPV.source_first_rational_caps
  have h2' : (∫ v : ℝ, v ^ 2 * affineSpectrum fapNodes 80 v) ≤
      (241 / 1000 : ℝ) := by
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
  exact (signed_log_affine_coupled_le fapNodes 80 hlen (by norm_num) hlast
    (3909 / 5000) hNorm).trans
      (RHFrontier.CoupledScalars.coupled_taylor_upper _ _ _ _ _ _
        hF hV1 h2' h4' h6' le_rfl)

end RHFrontier.NormCoupling

#print axioms RHFrontier.NormCoupling.fap_source_norm_coupled_cap
