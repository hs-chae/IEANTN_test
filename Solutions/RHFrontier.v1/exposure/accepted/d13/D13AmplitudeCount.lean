/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex), posthoc composition of the checked C27 and D13 proofs
-/
import D13SignedTransfer
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section
open Real Set MeasureTheory FixedFap
open RH080Next.Explicit RHFrontier.Exposure.Primitives
namespace RHFrontier.D13Amplitude

/-- Original m80-profile amplitude; exact kernel arithmetic on unchanged
source-associated nodes. This is an analytic/numerical kernel lemma, not a new
source-first C maximum-finder. The selected C27 proof is frozen separately. -/
theorem amplitude_0692 (v : ℝ) : |affineSpectrum fapNodes 80 v| ≤ (173/250:ℝ) := by
  apply RH080Next.Primal.affineSpectrum_abs_le _ _ _
    (by rw [FixedFap.len]; norm_num) (by norm_num)
  intro j hj
  have hall : fapNodes.all (fun a : ℚ => decide (|a| ≤ (173/250:ℚ))) = true := by
    decide +kernel
  have hall' : ∀ a ∈ fapNodes, |a| ≤ (173/250:ℚ) := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hall
  have h := RH080Next.ScalarInputBounds.node_abs_bound fapNodes _ hall' j (by omega)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
  exact h


/-- A posthoc consumer of the D13 source-fed central margin and C27 amplitude.
The original D13 endpoint/execution proofs and numerical parameters are unchanged. -/
theorem strict_count_0692 (I : Inputs) (hSigned : SignedCap SW) (x : ℝ) (hx : exp 42 ≤ x) (hx' : x ≤ exp 192) :
    sqrt x/(692*log x)-1 < ((strictPrimes x (right08 x)).card:ℝ) := by
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  let t := log x
  have ht : t ∈ Icc (42:ℝ) 192 :=
    ⟨(le_log_iff_exp_le hx0).mpr hx, (log_le_iff_le_exp hx0).mpr hx'⟩
  have ht0 : 0 < t := by linarith [ht.1]
  have hcd := RHFrontier.D13Transfer.central_08_lower I hSigned t ht
  have hcoef := centralPrimeSum_le_count fapNodes 80 (halfLogWidth (4/5) t) t (173/250:ℝ)
    (by linarith [ht.1]) (halfLogWidth_bounds (4/5) t (by norm_num) (by norm_num) ht.1).1.le
    (by norm_num) amplitude_0692
  have hnum := hcd.trans_le hcoef
  have hE : exp (t+2*halfLogWidth (4/5) t) = right08 x := by
    rw [central_right_endpoint (4/5) t (by norm_num) ht.1]
    simp [right08,t,exp_log hx0]
  have he : exp t = x := exp_log hx0
  rw [he,hE] at hnum
  have hcard := closed_card_le_strict x (right08 x) hx0.le
    (hE ▸ (exp_pos _).le)
  have hcr : ((realPrimesIoc x (right08 x)).card:ℝ) ≤ ((strictPrimes x (right08 x)).card:ℝ)+1 := by
    exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_left hcr (by positivity : 0 ≤ (173/250:ℝ)*t*exp (-t/2))
  have hf := hnum.trans_le hmul
  have hpos : 0 < (173/250:ℝ)*t*exp (-t/2) := by positivity
  have hf' := (div_lt_iff₀ hpos).mpr (by simpa only [mul_comm ((173/250:ℝ)*t*exp (-t/2))] using hf)
  have hEq : (1/1000:ℝ)/((173/250:ℝ)*t*exp (-t/2)) = sqrt x/(692*log x) := by
    rw [show -t/2 = -(t/2) by ring,exp_neg,exp_half,he]
    change (1/1000:ℝ)/((173/250:ℝ)*log x*(sqrt x)⁻¹) = _
    field_simp [(sqrt_pos.mpr hx0).ne', ht0.ne']
    norm_num
  rw [hEq] at hf'
  linarith only [hf']


#print axioms RHFrontier.D13Amplitude.amplitude_0692
#print axioms RHFrontier.D13Amplitude.strict_count_0692
end RHFrontier.D13Amplitude
