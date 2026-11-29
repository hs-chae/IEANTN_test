/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PocketCubeEndpoint

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
open Real MeasureTheory Set IEANTN.PrimeWindows
open RH080Next.Explicit RHFrontier.Exposure.Primitives IEANTN.CMSFunctional
namespace CubeCollars

abbrev MF : ℝ := 173/250
abbrev rankMax : ℝ := 49/500
abbrev KFR : ℝ := -(824/1000)

theorem fap_amplitude_sharp (v : ℝ) : |affineSpectrum fapNodes 80 v| ≤ MF := by
  apply RH080Next.Primal.affineSpectrum_abs_le _ _ _
    (by rw [fap_len]; norm_num) (by norm_num)
  intro j hj
  have hall : fapNodes.all (fun a : ℚ => decide (|a| ≤ (173/250:ℚ))) = true := by
    decide +kernel
  have hall' : ∀ a ∈ fapNodes, |a| ≤ (173/250:ℚ) := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hall
  have h := RH080Next.ScalarInputBounds.node_abs_bound fapNodes _ hall' j (by omega)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
  exact h

theorem fap_rank_residual (H : AnalyticInputs) (h : OldFapScalars) (c t : ℝ)
    (hc : (1/2:ℝ) ≤ c) (hc1 : c ≤ 1) (ht : 42 ≤ t) :
    explicitResidual c DF UF KFR t < centralPrimeSum fapNodes 80 (halfLogWidth c t) t := by
  have hs := fap_signed h
  obtain ⟨hf,ha,hv0,hv1,hmu,hj,hH,_⟩ := h
  let J := positiveLeak (affineSpectrum fapNodes 80)
  let A := nodalH fapNodes 80
  let D := nodalF0 fapNodes 80 - explicitPenalty * J
  have hj0 : 0 ≤ J := by unfold J positiveLeak; positivity
  have ha0 : 0 ≤ A := by unfold A nodalH; positivity
  have hd : DF ≤ D := by
    unfold D J explicitPenalty
    linarith only [hf,hj]
  have hk : explicitConstant c J A (-(2303/2000)) 16 ≤ KFR := by
    apply (const_cap (by linarith : 0 ≤ c) hc1 hj0 hj ha0 hH le_rfl).trans
    norm_num [explicitPenalty]
  have htransfer := RHFrontier.Analytic.actual_central_residual_lower_signed
    H.strip H.gw H.digamma H.zero H.zeroCount H.eta H.mv H.rh fapNodes 80 80
    (by norm_num) (by norm_num) fap_len fap_last
    (by rw [fap_len]; norm_num) (by unfold radius; rw [fap_len]; norm_num)
    ha hv0 (hv1.trans (by norm_num)) (hmu.trans (by norm_num))
    MF (by norm_num) (by norm_num) fap_amplitude_sharp
    c t 16 UF hc hc1 ht (by norm_num) (by norm_num)
    ((original_fap_norm H.brnorm).trans (by norm_num)) (by norm_num) (-(2303/2000)) hs
    (show 0 ≤ D by exact (by norm_num : 0 ≤ DF).trans hd)
  exact (RHFrontier.Scalars.residual_cap_mono c t DF D UF _ KFR (by linarith)
    (by linarith) hd hk).trans_lt htransfer

def widthFR (q t : ℝ) : ℝ := (UF+2*MF*q-2*reserve 3 UF (82/100) t)/DF

theorem widthFR_mono (q : ℝ) : MonotoneOn (widthFR q) (Ici 42) := by
  intro x hx y _ hxy
  change 42 ≤ x at hx
  unfold widthFR
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [reserve_anti (a:=3) (U:=UF) (B:=82/100) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith) hxy]

theorem widthFR_bounds {q t : ℝ} (hq : 0 ≤ q) (hq' : q ≤ rankMax) (ht : 42 ≤ t) :
    (2/3:ℝ) ≤ widthFR q t ∧ widthFR q t ≤ 1 := by
  constructor
  · apply le_trans _ (widthFR_mono q (show (42:ℝ) ∈ Ici 42 from mem_Ici.mpr le_rfl) ht ht)
    have hl : log (42/3:ℝ) ≤ (13863/5000:ℝ) :=
      (log_le_log (by norm_num) (by norm_num : (42/3:ℝ) ≤ 16)).trans log_sixteen_upper
    unfold widthFR reserve MF
    norm_num [DF,UF] at hl ⊢
    linarith only [hq,hl]
  · have hlog := log_div_ge_one (a:=3) (t:=t) (by norm_num) (by linarith)
    have hr : 0 ≤ reserve 3 UF (82/100) t := by
      unfold reserve
      exact div_nonneg (by linarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : 0 ≤ UF)])
        (by linarith)
    unfold widthFR MF
    apply (div_le_iff₀ (by norm_num : 0 < DF)).mpr
    norm_num [DF,UF,rankMax] at hq' hr ⊢
    linarith only [hq',hr]

theorem residual_widthFR {q t : ℝ} (hq : 0 ≤ q) (hq' : q ≤ rankMax) (ht : 42 ≤ t) :
    MF*q*t+(4/1000:ℝ) ≤ explicitResidual (widthFR q t) DF UF KFR t := by
  have ht0 : 0 < t := by linarith
  have h := (widthFR_bounds hq hq' ht).1
  have hl : log (t/3) ≤ log (widthFR q t*t/2) := by
    apply log_le_log (by positivity)
    linarith [mul_le_mul_of_nonneg_right h ht0.le]
  have h1 : (widthFR q t*DF-UF)*t/2 = MF*q*t-(UF*log (t/3)+82/100) := by
    unfold widthFR reserve
    field_simp [ht0.ne', show DF ≠ 0 by norm_num]
    ring
  unfold explicitResidual
  rw [h1]
  linarith only [mul_le_mul_of_nonneg_left hl (by norm_num : 0 ≤ UF)]

theorem fap_rank_contour (H : AnalyticInputs) (h : OldFapScalars) (q t : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ rankMax) (ht : 42 ≤ t) :
    q*sqrt (exp t) <
      ((primesBetween (exp t) (exp t+widthFR q t*sqrt (exp t)*log (exp t))).card : ℝ) := by
  let c := widthFR q t
  let d := halfLogWidth c t
  let a := exp t
  let b := exp (t+2*d)
  have hc : (1/2:ℝ) ≤ c := (by norm_num : (1/2:ℝ) ≤ 2/3).trans (widthFR_bounds hq hq' ht).1
  have hc1 : c ≤ 1 := (widthFR_bounds hq hq' ht).2
  have hd := (halfLogWidth_bounds c t hc hc1 ht).1
  have hR := (residual_widthFR hq hq' ht).trans_lt (fap_rank_residual H h c t hc hc1 ht)
  have hM := centralPrimeSum_le_count fapNodes 80 d t MF (by linarith) hd.le
    (by norm_num) fap_amplitude_sharp
  have hcard := realPrimesIoc_card_le (a:=a) (b:=b) (exp_pos _).le (exp_pos _).le
  have hcardr : ((realPrimesIoc a b).card:ℝ) ≤ (primesBetween a b).card + 1 := by
    exact_mod_cast hcard
  have ht0 : 0 < t := by linarith
  have hwpos : 0 < MF*t*exp (-t/2) := mul_pos (mul_pos (by norm_num) ht0) (exp_pos _)
  have hbound : MF*t*exp (-t/2) < (4/1000:ℝ) := by
    have hm := polynomial_exp_decay t ht 1 (by norm_num) (by norm_num)
    norm_num at hm
    have hT := hm.trans_lt ((mul_lt_mul_of_pos_left exp_neg_twenty_one_upper
      (by norm_num : (0:ℝ)<42)).trans (show (42:ℝ)*(1/1050000000) < 4/1000 by norm_num))
    calc
      _ ≤ t*exp (-t/2) := by
        rw [mul_assoc]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)
      _ < _ := hT
  have hR' : MF*q*t+(4/1000:ℝ) < MF*t*exp (-t/2)*((primesBetween a b).card + 1) := by
    exact hR.trans_le (hM.trans (mul_le_mul_of_nonneg_left hcardr hwpos.le))
  have hh : MF*q*t < MF*t*exp (-t/2)*(primesBetween a b).card := by
    rw [mul_add,mul_one] at hR'
    linarith only [hR',hbound]
  have hId : MF*t*exp (-t/2)*(q*sqrt (exp t)) = MF*q*t := by
    rw [← exp_half, show -t/2 = -(t/2) by ring, exp_neg]
    field_simp
  rw [← hId] at hh
  have hFin := lt_of_mul_lt_mul_left hh hwpos.le
  rw [show b = exp t+c*sqrt (exp t)*log (exp t) from central_right_endpoint c t hc ht] at hFin
  exact hFin

theorem fap_rank_cubes (H : AnalyticInputs) (h : OldFapScalars) (n : ℕ) (hn : 1202605 ≤ n)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ rankMax) :
    HasCollars n (reach (widthFR q) (cube n)) (reach (widthFR q) (cube (n+1))) q := by
  have hl := (exp42_iff n).mpr hn
  have hr := (exp42_iff (n+1)).mpr (by omega)
  have h0 : ∀ t : ℝ, 42 ≤ t → 0 ≤ widthFR q t := fun _ ht =>
    (by norm_num : (0:ℝ) ≤ 2/3).trans (widthFR_bounds hq hq' ht).1
  have hr0 : 0 ≤ reach (widthFR q) (cube (n+1)) := by
    unfold reach
    exact mul_nonneg (mul_nonneg (h0 _ (log_at_least hr)) (sqrt_nonneg _))
      (log_nonneg (one_le_of_exp (by norm_num) hr))
  refine collars_of_forward (by omega : 2981 ≤ n) hl (reach_mono (by norm_num) (widthFR_mono q) h0)
    hr0 (reach_le (by norm_num) hr ((widthFR_bounds hq hq' (log_at_least hr)).2.trans (by norm_num)))
    q hq ?_
  intro x hx _
  have hx' := hl.trans hx
  have hC := fap_rank_contour H h q (log x) hq hq' (log_at_least hx')
  rw [exp_log ((exp_pos 42).trans_le hx')] at hC
  exact hC

theorem enhanced_rank_cubes (H : AnalyticInputs) (n : ℕ) (hn : 1202605 ≤ n) :
    HasCollars n (reach (widthFR rankMax) (cube n)) (reach (widthFR rankMax) (cube (n+1))) rankMax :=
  fap_rank_cubes H fap_scalar_recheck n hn rankMax (by norm_num) le_rfl

#print axioms fap_amplitude_sharp
#print axioms fap_rank_contour
#print axioms enhanced_rank_cubes
end CubeCollars
