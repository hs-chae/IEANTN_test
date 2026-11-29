/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CubeOccupancyBase
import PopulationAffineFacts

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
noncomputable section
open Real Set MeasureTheory
namespace CubeOccupancy
open RH080Next.Explicit
open RHFrontier.Population

abbrev popNodes := RHFrontier.Population.Data.affineNodes

def qH (nodes : List ℚ) (m : ℕ) : ℚ :=
  max 0 (nodes.getD m 0) + ∑ j ∈ Finset.Ico m (nodes.length - 1),
    max 0 (max 0 (nodes.getD (j+1) 0) - max 0 (nodes.getD j 0))

def qMu (nodes : List ℚ) (m : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (nodes.length - 1),
    ((6 * (j : ℚ)^2 + 4*j + 1) * |nodes.getD j 0| +
      (6 * (j : ℚ)^2 + 8*j + 3) * |nodes.getD (j+1) 0|)) / (6 * (m : ℚ)^3)

theorem qH_cast (nodes : List ℚ) (m : ℕ) : (qH nodes m : ℝ) = nodalH nodes m := by
  unfold qH nodalH node
  push_cast
  rfl

theorem qMu_cast (nodes : List ℚ) (m : ℕ) : (qMu nodes m : ℝ) = nodalMu2Upper nodes m := by
  unfold qMu nodalMu2Upper node
  push_cast
  rfl

theorem new_input_caps : qV1 popNodes 80 ≤ 18 ∧ qH popNodes 80 ≤ 2/9 ∧
    qMu popNodes 80 ≤ 11/20 := by decide +kernel

theorem pop_caps : nodalV1 popNodes 80 ≤ 18 ∧ nodalH popNodes 80 ≤ 2/9 ∧
    nodalMu2Upper popNodes 80 ≤ 11/20 := by
  rw [←qV1_cast, ←qH_cast, ←qMu_cast]
  obtain ⟨hV,hH,hMu⟩ := new_input_caps
  refine ⟨by exact_mod_cast hV, ?_, ?_⟩
  · have h := (Rat.cast_le (K := ℝ)).mpr hH
    norm_num at h
    exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr hMu
    norm_num at h
    exact h

abbrev pu : ℝ := 1681335/1000000
abbrev pc : ℝ := 19/20
abbrev popJ := IEANTN.CMSFunctional.positiveLeak (affineSpectrum popNodes 80)

theorem pop_denom : (1781488/1000000 : ℝ) ≤ nodalF0 popNodes 80 - explicitPenalty*popJ := by
  obtain ⟨hF, _, _, _, hJ⟩ := real_scalar_caps
  unfold explicitPenalty
  linarith

theorem pop_signed : nodalSignedLogUpper popNodes 80 (3/8) ≤ -1 := by
  obtain ⟨hV,hH,hMu⟩ := pop_caps
  obtain ⟨hF,_,_,_,_⟩ := real_scalar_caps
  obtain ⟨hLo,hHi⟩ := log_three_eighths_bounds
  have hV0 : 0 ≤ nodalV1 popNodes 80 := by unfold nodalV1; positivity
  have hden : 2*(6283/2000:ℝ)^2 ≤ 2*π^2 := by nlinarith [pi_gt_d4, pi_pos]
  have hVT : nodalV1 popNodes 80/(2*π^2) ≤ 18/(2*(6283/2000:ℝ)^2) :=
    (div_le_div_of_nonneg_left hV0 (by norm_num) hden).trans
      (div_le_div_of_nonneg_right hV (by norm_num))
  have hFc : (18484354/10000000:ℝ)*(1+613/625) ≤ nodalF0 popNodes 80*(1-log (3/8)) :=
    mul_le_mul hF (by linarith) (by norm_num) (by linarith)
  have hM := mul_le_mul hMu
    (show (1/9:ℝ)-log (3/8)/3 ≤ 1/9+9809/10000/3 by linarith)
    (show (0:ℝ) ≤ 1/9-log (3/8)/3 by linarith) (by norm_num)
  have hM0 : 0 ≤ nodalMu2Upper popNodes 80 := by unfold nodalMu2Upper; positivity
  have hM' : 4*π^2*(nodalMu2Upper popNodes 80*((1/9:ℝ)-log (3/8)/3)) ≤
      40*((11/20 : ℝ)*(1/9+9809/10000/3)) := by
    apply mul_le_mul _ hM (mul_nonneg hM0 (by linarith)) (by norm_num)
    nlinarith [pi_lt_d4, pi_pos]
  unfold nodalSignedLogUpper
  linarith

theorem pop_K : explicitConstant pc popJ (nodalH popNodes 80)
    (nodalSignedLogUpper popNodes 80 (3/8)) 1 ≤ 1 := by
  have hH := pop_caps.2.1
  have hS := pop_signed
  norm_num [explicitConstant, mvBlockDenom, explicitPenalty]
  linarith

theorem pop_residual (t : ℝ) (ht : 42 ≤ t) :
    t/200+1 ≤ explicitResidual pc (nodalF0 popNodes 80 - explicitPenalty*popJ) pu
      (explicitConstant pc popJ (nodalH popNodes 80)
        (nodalSignedLogUpper popNodes 80 (3/8)) 1) t := by
  have h := RHFrontier.Scalars.residual_cap_mono pc t (1781488/1000000) _ pu _ 1 (by norm_num [pc])
    (by linarith) pop_denom pop_K
  apply le_trans _ h
  have hlog := two_le_log_of_fifteen_le (pc*t/2) (by unfold pc; linarith)
  norm_num [explicitResidual, pc, pu]
  linarith

/-- The exact seven source predicates in the quantitative analytic transfer.
    BR periodization is kept separately, as it is used by the numerical norm. -/
structure AnalyticSources : Prop where
  br : SourceBRFourierNormStrip
  cms : SourceCMSGuinandWeil
  digamma : SourceDLMFDigammaIntegral
  zero : SourceCMSZeroPartialSummationProofScheme
  zeroCount : SourceCMSZeroCounting
  eta : SourceDLMFRealEtaIntegral
  mv : SourceMontgomeryVaughan

theorem pop_actual_halfopen (src : AnalyticSources) (norm : SourceBRFourierNormFive)
    (rh : RiemannHypothesis) (t : ℝ) (ht : 42 ≤ t) :
    (t/200+1) < t*exp (-t/2) *
      ((realPrimesIoc (exp t) (exp t + pc*sqrt (exp t)*log (exp t))).card : ℝ) := by
  have hl := affineNodes_length
  have hR : radius popNodes 80 ≤ 10 := by norm_num [radius, hl]
  have hMu : nodalMu2Upper popNodes 80 ≤ 200 := pop_caps.2.2.trans (by norm_num)
  have hW (v : ℝ) : |affineSpectrum popNodes 80 v| ≤ 1 :=
    (window_amplitude_bound v).trans (by norm_num)
  have hD : 0 ≤ nodalF0 popNodes 80-explicitPenalty*popJ := pop_denom.trans' (by norm_num)
  obtain ⟨hF,hA,hV0,hV1,hJ⟩ := real_scalar_caps
  have hL := actual_central_residual_lower src.br src.cms src.digamma src.zero src.zeroCount
    src.eta src.mv rh popNodes 80 80 (by norm_num) (by norm_num) hl terminal_zero
    (by rw [hl]; norm_num) hR hA hV0 hV1 hMu 1 (by norm_num) (by norm_num) hW
    pc t 1 pu (by norm_num [pc]) (by norm_num [pc]) ht (by norm_num) (by norm_num)
    (RHFrontier.Exposure.Primitives.population_norm norm) (by norm_num [pu]) hD
  have hd := (halfLogWidth_bounds pc t (by norm_num [pc]) (by norm_num [pc]) ht).1.le
  have hU := centralPrimeSum_le_count popNodes 80 (halfLogWidth pc t) t 1
    (by linarith) hd (by norm_num) hW
  rw [central_right_endpoint pc t (by norm_num [pc]) ht, one_mul] at hU
  exact ((pop_residual t ht).trans_lt hL).trans_le hU

theorem strict_from_halfopen {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ}
    (h : k+1 ≤ (realPrimesIoc x y).card) : Has k x y := by
  let P := realPrimesIoc x y
  let S := P.filter (fun (p : ℕ) => (p : ℝ) < y)
  let E := P \ S
  have hs : S ⊆ P := Finset.filter_subset _ _
  have he : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have eq (r : ℕ) (hr : r ∈ E) : (r : ℝ) = y := by
      have hr' := Finset.mem_sdiff.mp hr
      have hle := ((mem_realPrimesIoc x y hx hy r).mp hr'.1).2.2
      have hge : y ≤ (r : ℝ) := le_of_not_gt (fun hlt => hr'.2 (Finset.mem_filter.mpr ⟨hr'.1,hlt⟩))
      exact le_antisymm hle hge
    exact_mod_cast (eq p hp).trans (eq q hq).symm
  have hcard : E.card = P.card-S.card := Finset.card_sdiff_of_subset hs
  have hk : k ≤ S.card := by change k+1 ≤ P.card at h; omega
  obtain ⟨s,hsub,hcard⟩ := Finset.exists_subset_card_eq hk
  refine ⟨s,hcard,?_⟩
  intro p hp
  have hm := Finset.mem_filter.mp (hsub hp)
  have hi := (mem_realPrimesIoc x y hx hy p).mp hm.1
  exact ⟨hi.1,hi.2.1,hm.2⟩

theorem pop_has_four (src : AnalyticSources) (norm : SourceBRFourierNormFive)
    (rh : RiemannHypothesis) (x : ℝ) (hx : exp 42 ≤ x) :
    Has 4 x (x + pc*sqrt x*log x) := by
  have hx0 := (exp_pos 42).trans_le hx
  let t := log x
  have ht : 42 ≤ t := (le_log_iff_exp_le hx0).mpr hx
  have hE : exp t = x := exp_log hx0
  let Y := x + pc*sqrt x*log x
  have hY0 : 0 ≤ Y := by
    have hlog : 0 ≤ log x := ht.trans' (by norm_num)
    unfold Y pc
    positivity
  apply strict_from_halfopen hx0.le hY0
  have hC := pop_actual_halfopen src norm rh t ht
  rw [hE] at hC
  change t/200+1 < t*exp (-t/2)*((realPrimesIoc x Y).card:ℝ) at hC
  have hdec := polynomial_exp_decay t ht 1 (by norm_num) (by norm_num)
  norm_num at hdec
  have hw0 : 0 ≤ t*exp (-t/2) := by
    have : 0 ≤ t := by linarith
    positivity
  have hw : t*exp (-t/2) < 1/1000 := by linarith [exp_neg_twenty_one_upper]
  by_contra hh
  have hn : (realPrimesIoc x Y).card ≤ 4 := by omega
  have hn' : ((realPrimesIoc x Y).card : ℝ) ≤ 4 := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_left hn' hw0
  linarith

#print axioms pop_actual_halfopen
#print axioms pop_has_four
end CubeOccupancy
