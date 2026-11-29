/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant D13; source-refinement integration
-/
import D13FapSlabs
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real Set MeasureTheory
open RH080Next.Explicit
namespace FixedFap

theorem split_Ioi_at (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hi : IntegrableOn f (Ioi a)) :
    (∫ u in Ioi a, f u) = (∫ u in a..b, f u) + ∫ u in Ioi b, f u := by
  have hs : Ioc a b ∪ Ioi b = Ioi a := by
    ext u
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      by_cases hu : u ≤ b
      · exact Or.inl ⟨h,hu⟩
      · exact Or.inr (lt_of_not_ge hu)
  have hd : Disjoint (Ioc a b) (Ioi b) := by
    rw [disjoint_left]
    intro u hu hv
    exact (not_lt_of_ge hu.2) hv
  have hIoc : IntegrableOn f (Ioc a b) := hi.mono_set (fun u hu => hu.1)
  have hIoi : IntegrableOn f (Ioi b) := hi.mono_set (Ioi_subset_Ioi hab)
  have h := setIntegral_union hd measurableSet_Ioi hIoc hIoi
  rwa [hs, ← intervalIntegral.integral_of_le hab] at h

theorem interval_log_upper (F : ℝ → ℝ) (a b C : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hC : b ≤ C) (hF : Continuous F) :
    (∫ u in a..b, |F u| * log u) ≤ log C*(∫ u in a..b, |F u|) := by
  rw [← intervalIntegral.integral_const_mul]
  have hf : ContinuousOn (fun u => |F u| * log u) (uIcc a b) :=
    hF.abs.continuousOn.mul (continuousOn_log.mono (by
      rw [uIcc_of_le hab]; intro u hu; exact ne_of_gt (ha.trans_le hu.1)))
  apply intervalIntegral.integral_mono_on hab (hf.intervalIntegrable (μ := volume))
    ((hF.abs.const_mul _).intervalIntegrable (μ := volume) _ _)
  intro u hu
  rw [mul_comm (log C)]
  exact mul_le_mul_of_nonneg_left (log_le_log (ha.trans_le hu.1) (hu.2.trans hC)) (abs_nonneg _)

theorem shift_tail_integral (A : ℝ) (hA : 0 < A) :
    (∫ u in Ioi A, log (u/A)/u^2) = 1/A := by
  let g : ℝ → ℝ := fun u => log (u/A)/u^2
  have h := integral_comp_mul_left_Ioi' g 1 hA
  simp only [mul_one, smul_eq_mul] at h
  rw [show (fun x => g (A*x)) = (fun x => (1/A^2)*(log x/x^2)) by
    funext x
    dsimp [g]
    rw [mul_comm A x, mul_div_cancel_right₀ x hA.ne', mul_pow]
    ring] at h
  rw [integral_const_mul, integral_log_div_sq_tail] at h
  change _ = ∫ u in Ioi A, log (u/A)/u^2 at h
  rw [← h]
  field_simp

theorem shift_tail_upper (F : ℝ → ℝ) (A v : ℝ) (hA : 1 ≤ A) (hv : 0 ≤ v)
    (hF : Continuous F) (hm : Integrable (fun u => |F u|))
    (htail : ∀ u : ℝ, 1 < u → |F u| ≤ v/u^2) :
    (∫ u in Ioi A, |F u| * log u) ≤ log A*(∫ u in Ioi A, |F u|)+v/A := by
  have hAp : 0 < A := by linarith
  have hlog := integrableOn_signed_log_of_continuous_tail F hF v htail
  have hlg : IntegrableOn (fun u => |F u| * log u) (Ioi A) :=
    hlog.mono_set (Ioi_subset_Ioi hAp.le)
  have hconst : IntegrableOn (fun u => log A*|F u|) (Ioi A) := hm.integrableOn.const_mul _
  have hig : IntegrableOn (fun u => |F u| * log (u/A)) (Ioi A) := by
    apply (hlg.sub hconst).congr
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := A))] with u hu
    have hu' : A < u := hu
    rw [log_div (hAp.trans hu').ne' hAp.ne']
    simp only [Pi.sub_apply]
    ring
  have hif : IntegrableOn (fun u => v*(log (u/A)/u^2)) (Ioi A) := by
    have hhb : IntegrableOn (fun u : ℝ => v*(log u/u^2)) (Ioi 1) :=
      integrable_log_div_sq_tail.const_mul v
    have hh := hhb.mono_set (Ioi_subset_Ioi hA)
    apply hh.mono'
    · exact (show Measurable (fun u : ℝ => v*(log (u/A)/u^2)) from by fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := A))] with u hu
      have hu' : A < u := hu
      have huu : 0 < u := hAp.trans hu'
      have harg : (1:ℝ) ≤ u/A := (le_div_iff₀ hAp).mpr (by simpa using hu'.le)
      have hh0 := log_nonneg harg
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ v*(log (u/A)/u^2))]
      apply mul_le_mul_of_nonneg_left _ hv
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [log_div huu.ne' hAp.ne']
      linarith [log_nonneg hA]
  have hE : (∫ u in Ioi A, |F u| * log u) =
      (∫ u in Ioi A, log A*|F u|) + ∫ u in Ioi A, |F u| * log (u/A) := by
    rw [← integral_add hconst hig]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu' : A < u := hu
    dsimp only
    rw [log_div (hAp.trans hu').ne' hAp.ne']
    ring
  have htail' := setIntegral_mono_on hig hif measurableSet_Ioi (fun u hu => by
    have hu' : A < u := hu
    have harg : (1:ℝ) ≤ u/A := (le_div_iff₀ hAp).mpr (by simpa using hu'.le)
    calc
      _ ≤ (v/u^2)*log (u/A) := mul_le_mul_of_nonneg_right (htail u (hA.trans_lt hu')) (log_nonneg harg)
      _ = _ := by ring)
  rw [integral_const_mul, shift_tail_integral A hAp] at htail'
  rw [hE, integral_const_mul]
  linear_combination htail'

/-- Subtract the local masses already spent below cutoffs 1 and 2 from the
same total norm. Only the last positive tail incurs an envelope loss. -/
theorem localized_signed_log (F : ℝ → ℝ) (v τ t1 t2 A U m1 m2 S : ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ t1) (ht1 : t1 ≤ 1) (ht12 : t1 ≤ t2)
    (ht2 : t2 ≤ 2) (htA : t2 ≤ A) (hA : 2 ≤ A) (hv : 0 ≤ v)
    (hF : Continuous F) (he : Function.Even F)
    (hm : Integrable (fun u => |F u|))
    (htail : ∀ u : ℝ, 1 < u → |F u| ≤ v/u^2)
    (hU : (∫ u : ℝ, |F u|) ≤ U)
    (h1 : m1 ≤ 2*(∫ u in (0:ℝ)..t1, |F u|))
    (h2 : m2 ≤ 2*(∫ u in (0:ℝ)..t2, |F u|))
    (hS : 2*(∫ u in (0:ℝ)..τ, |F u| * log u) ≤ S) :
    (∫ u : ℝ, |F u| * log |u|) ≤ S+log 2*(U-m1)+(log A-log 2)*(U-m2)+2*v/A := by
  let g : ℝ → ℝ := fun u => |F u| * log u
  let w : ℝ → ℝ := fun u => |F u|
  have ht10 : 0 < t1 := hτ.trans_le hτ1
  have ht20 : 0 < t2 := ht10.trans_le ht12
  have hg := integrableOn_signed_log_of_continuous_tail F hF v htail
  change IntegrableOn g (Ioi 0) at hg
  have hg_mono (a : ℝ) (ha : 0 ≤ a) : IntegrableOn g (Ioi a) :=
    hg.mono_set (Ioi_subset_Ioi ha)
  have e0 := split_Ioi_at g 0 τ hτ.le hg
  have e1 := split_Ioi_at g τ t1 hτ1 (hg_mono τ hτ.le)
  have e2 := split_Ioi_at g t1 t2 ht12 (hg_mono t1 ht10.le)
  have e3 := split_Ioi_at g t2 A htA (hg_mono t2 ht20.le)
  have ew1 := split_Ioi_at w 0 t1 ht10.le hm.integrableOn
  have ew2 := split_Ioi_at w 0 t2 ht20.le hm.integrableOn
  have ew3 := split_Ioi_at w t1 t2 ht12 hm.integrableOn
  have ew4 := split_Ioi_at w t2 A htA hm.integrableOn
  have hI1 := interval_log_upper F τ t1 1 hτ hτ1 ht1 hF
  simp only [log_one, zero_mul] at hI1
  have hI2 := interval_log_upper F t1 t2 2 ht10 ht12 ht2 hF
  have hI3 := interval_log_upper F t2 A A ht20 htA le_rfl hF
  have hT := shift_tail_upper F A v (by linarith) hv hF hm htail
  have hme (u : ℝ) : |F (|u|)| = |F u| := by
    by_cases hu : 0 ≤ u
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg (lt_of_not_ge hu), he u]
  have heW : (∫ u : ℝ, w u) = 2*(∫ u in Ioi (0:ℝ), w u) := by
    have hx : (fun u : ℝ => w u) = (fun u => w |u|) := by funext u; exact (hme u).symm
    conv_lhs => rw [hx, integral_comp_abs]
  have heG : (∫ u : ℝ, |F u| * log |u|) = 2*(∫ u in Ioi (0:ℝ), g u) := by
    have hx : (fun u : ℝ => |F u| * log |u|) = (fun u => g |u|) := by
      funext u; unfold g; rw [hme]
    rw [hx, integral_comp_abs]
  change (∫ u : ℝ, w u) ≤ U at hU
  rw [heW] at hU
  change m1 ≤ 2*(∫ u in (0:ℝ)..t1, w u) at h1
  change m2 ≤ 2*(∫ u in (0:ℝ)..t2, w u) at h2
  have hmass1 : 2*(∫ u in Ioi t1, w u) ≤ U-m1 := by linarith only [ew1,hU,h1]
  have hmass2 : 2*(∫ u in Ioi t2, w u) ≤ U-m2 := by linarith only [ew2,hU,h2]
  have n1 := mul_le_mul_of_nonneg_left hmass1 (log_nonneg (by norm_num : (1:ℝ)≤2))
  have n2 := mul_le_mul_of_nonneg_left hmass2
    (sub_nonneg.mpr (log_le_log (by norm_num : (0:ℝ)<2) hA))
  have ee1 := congrArg (fun y : ℝ => log (2:ℝ)*y) ew3
  have ee2 := congrArg (fun y : ℝ => log A*y) ew4
  change (∫ u in τ..t1, g u) ≤ 0 at hI1
  change (∫ u in t1..t2, g u) ≤ log 2*(∫ u in t1..t2, w u) at hI2
  change (∫ u in t2..A, g u) ≤ log A*(∫ u in t2..A, w u) at hI3
  change (∫ u in Ioi A, g u) ≤ log A*(∫ u in Ioi A, w u)+v/A at hT
  change 2*(∫ u in (0:ℝ)..τ, g u) ≤ S at hS
  rw [heG]
  linear_combination 2*e0 + 2*e1 + 2*e2 + 2*e3 + 2*hI1 + 2*hI2 + 2*hI3 +
    2*hT + hS + n1 + n2 - 2*ee1 - 2*ee2

#print axioms localized_signed_log
end FixedFap
