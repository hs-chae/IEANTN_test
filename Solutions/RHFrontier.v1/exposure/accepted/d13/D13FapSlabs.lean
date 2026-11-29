/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant D13; source-refinement integration
-/
import D13LocalTransfer
import FrontierMomentPVPack
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
open Real Set MeasureTheory
namespace FixedFap
open RH080Next.Explicit RHFrontier.Analytic RHFrontier.Scalars
open RHFrontier.Exposure RHFrontier.Exposure.Primitives RHFrontier.Moments
open IEANTN.CMSFunctional

abbrev U : ℝ := (7817960157900848 : ℝ) / 10000000000000000
abbrev D0 : ℝ := 574071/625000
abbrev J : ℝ := positiveLeak (affineSpectrum fapNodes 80)
abbrev H : ℝ := nodalH fapNodes 80
abbrev D : ℝ := nodalF0 fapNodes 80 - explicitPenalty * J

theorem len : fapNodes.length = 401 := RH080Next.FapPV.Data.affineNodes_length

theorem last : node fapNodes 400 = 0 := by
  have h := RH080Next.FapPV.Data.affineNodes_terminal
  unfold node
  change ((RH080Next.FapPV.Data.affineNodes.getD 400 0 : ℚ) : ℝ) = 0
  rw [List.getD_eq_getElem?_getD]
  rw [show RH080Next.FapPV.Data.affineNodes[400]? = some 0 by
    simp [RH080Next.FapPV.Data.affineNodes, List.getElem?_append_right,
      RH080Next.FapPV.Data.nodes_length]]
  simp

theorem rad : radius fapNodes 80 ≤ 10 := by norm_num [radius, len]

theorem signed_coarse (h : OldFapScalars) :
    (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤ -(2303/2000:ℝ) := by
  obtain ⟨hF, hA, hV0, hV, hM, hJ, hH, hW⟩ := h
  have hl : 2 ≤ fapNodes.length := by rw [len]; decide
  have hz : node fapNodes (fapNodes.length-1) = 0 := by rw [len]; exact last
  have hm : 0 < (80:ℕ) := by decide
  obtain ⟨q2, q4, q6⟩ := source_moment_caps
  have a2 : ((qFullMoment 2 fapNodes 80 : ℚ) : ℝ) ≤ 241/1000 := by simpa using (Rat.cast_le (K := ℝ)).mpr q2
  have a4 : (1/8:ℝ) ≤ (qFullMoment 4 fapNodes 80 : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr q4
  have a6 : ((qAbsoluteMomentUpper 6 fapNodes 80 : ℚ) : ℝ) ≤ 3/25 := by simpa using (Rat.cast_le (K := ℝ)).mpr q6
  have e2 := integral_sq_affineSpectrum_eq_qFullMoment fapNodes 80 hl hm hz
  have e4 := integral_four_affineSpectrum_eq_qFullMoment fapNodes 80 hl hm hz
  have e6 := integral_six_abs_affineSpectrum_le_qAbsoluteMomentUpper fapNodes 80 hl hm hz
  apply (RHFrontier.SignedLog.signed_log_affine_quartic_le fapNodes 80 hl hm hz).trans
  exact half_taylor_signed_upper _ _ _ _ _ hF hV (e2.trans_le a2) (a4.trans_eq e4.symm) (e6.trans a6)

theorem log_lb (n : ℕ) (r x : ℝ) (j : ℕ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hj : 0 < j) (hx : 0 < x)
    (h : (27183/10000:ℝ)^n *
      ((∑ i ∈ Finset.range j, r^i/(i.factorial:ℝ)) +
        r^j*((j:ℝ)+1)/((j.factorial:ℝ)*j)) ≤ x) :
    (n:ℝ)+r ≤ log x := by
  apply (le_log_iff_exp_le hx).mpr
  rw [exp_add]
  exact (mul_le_mul (exp_nat_upper n) (exp_bound' hr hr1 hj)
    (exp_pos r).le (by positivity)).trans h

abbrev Kcap (c S a : ℝ) : ℝ :=
    S+(explicitPenalty*(20371547/1000000000)*c*(13863/5000) +
      explicitPenalty*(57139/500000)/8)/(1-2*(13863/5000)/a)+(3/2500)

theorem cap_of_slab (c S a t : ℝ) (hc : 0 ≤ c) (ha : 42 ≤ a) (ht : a ≤ t)
    (h : OldFapScalars) : localConstant c J H S 16 t ≤ Kcap c S a := by
  obtain ⟨hF, hA, hV0, hV, hM, hJ, hH, hW⟩ := h
  have hJ0 : 0 ≤ J := by
    apply integral_nonneg
    intro v
    exact le_max_left _ _
  have hH0 : 0 ≤ H := by dsimp [H, nodalH]; positivity
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := by linarith
  have hl0 : 0 ≤ log (16:ℝ) := log_nonneg (by norm_num)
  let qlo : ℝ := 1-2*(13863/5000:ℝ)/a
  have hq0 : 0 < qlo := by
    dsimp [qlo]
    have hh := (div_lt_one ha0).mpr (show 2*(13863/5000:ℝ) < a by linarith)
    linarith
  have hq : qlo ≤ mvBlockDenom 16 t := by
    dsimp [qlo, mvBlockDenom]
    have hi : 2*log (16:ℝ)/t ≤ 2*(13863/5000:ℝ)/a := by gcongr <;> exact log_sixteen_upper
    linarith
  have hb : 0 ≤ explicitPenalty := by norm_num [explicitPenalty]
  have hn : explicitPenalty*J*c*log 16+explicitPenalty*H/8 ≤
      explicitPenalty*(20371547/1000000000)*c*(13863/5000)+explicitPenalty*(57139/500000)/8 := by
    gcongr
    exact log_sixteen_upper
  have hnon : 0 ≤ explicitPenalty*(20371547/1000000000)*c*(13863/5000)+explicitPenalty*(57139/500000)/8 := by positivity
  have hd := (div_le_div_of_nonneg_right hn (hq0.le.trans hq)).trans
    (div_le_div_of_nonneg_left hnon hq0 hq)
  unfold localConstant Kcap
  dsimp [qlo] at hd
  linear_combination hd

theorem apply_slab
    (hBR5 : SourceBRFourierNormFive) (hBR : SourceBRFourierNormStrip)
    (hCMS : SourceCMSGuinandWeil) (hDigamma : SourceDLMFDigammaIntegral)
    (hZero : SourceCMSZeroPartialSummationProofScheme) (hCount : SourceCMSZeroCounting)
    (hEta : SourceDLMFRealEtaIntegral) (hMV : SourceMontgomeryVaughan) (hRH : RiemannHypothesis)
    (h : OldFapScalars)
    (c S a b t : ℝ) (hc : 1/2 ≤ c) (hc1 : c ≤ 1) (ha : 42 ≤ a) (ht : t ∈ Icc a b)
    (hs : (∫ u : ℝ, |inverseCosine (affineSpectrum fapNodes 80) u| * log |u|) ≤ S)
    (haR : (1/1000000:ℝ) ≤ explicitResidual c D0 U (Kcap c S a) a)
    (hbR : (1/1000000:ℝ) ≤ explicitResidual c D0 U (Kcap c S a) b) :
    ∃ p : ℕ, Nat.Prime p ∧ exp t < (p:ℝ) ∧ (p:ℝ) < exp t+c*sqrt (exp t)*log (exp t) := by
  have hc0 : 0 < c := by linarith
  have ht42 : 42 ≤ t := ha.trans ht.1
  have hR := (le_min haR hbR).trans
    (explicitResidual_slab_lower c D0 U (Kcap c S a) a b t hc0 (by norm_num) (by linarith) ht)
  have hD0 := fap_denominator_lower _ _ h.1 h.2.2.2.2.2.1
  have hD : 0 ≤ D := (by norm_num : 0 ≤ D0).trans hD0
  have hK := cap_of_slab c S a t hc0.le ha ht.1 h
  have hres := hR.trans (residual_cap_mono c t D0 D U _ _ hc0.le (by linarith) hD0 hK)
  obtain ⟨hF, hA, hV0, hV, hM, hJ, hH, hW⟩ := h
  exact local_prime hBR hCMS hDigamma hZero hCount hEta hMV hRH
    fapNodes 80 80 (by decide) (by decide) len last (by rw [len]; decide)
    rad hA hV0 (hV.trans (by norm_num)) (hM.trans (by norm_num)) 1
    (by norm_num) (by norm_num) hW c t 16 U hc hc1 ht42 (by norm_num) (by norm_num)
    (original_fap_norm hBR5) (by norm_num) S hs hD hres

#print axioms signed_coarse
#print axioms apply_slab
end FixedFap
