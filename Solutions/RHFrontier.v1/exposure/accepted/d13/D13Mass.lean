/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN controlled exposure participant D13; source-refinement integration
-/
import D13SourceBufferTransport
import D13Samples
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
noncomputable section
open Real Set MeasureTheory
open scoped BigOperators
open RH080Next.Primal RH080Next.Primal.FapFFTKernel RH080Next.FFT.IntegerModel
open RH080Next.Explicit RHFrontier.Exposure.Primitives
namespace FixedFap

abbrev F := inverseCosine (affineSpectrum fapNodes 80)

theorem contF : Continuous F := continuous_inverseCosine _
  (integrable_affineSpectrum fapNodes 80 (by rw [len]; decide) (by decide))

theorem integF : Integrable (fun u : ℝ => |F u|) :=
  (integrable_inverseCosine_affineSpectrum fapNodes 80 (by rw [len]; decide) (by decide)
    (by rw [len]; exact last)).abs

def ww (j : Fin 400) : ℝ := seriesWeight realCoefficient j / 80
def kk (j : Fin 400) : ℝ := frequency j / 80

theorem trigF_eq : trigF = trigPolynomial ww kk := by
  funext u
  unfold trigF trigPolynomial cosineSeries
  rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  unfold ww kk
  rw [show frequency (j:ℕ) / 80 * u = frequency (j:ℕ) * (u/80) by ring]
  ring

theorem contTrig : Continuous trigF := by
  rw [trigF_eq]
  unfold trigPolynomial
  fun_prop

theorem trig_curv : curvatureBudget ww kk ≤ 10 := by
  unfold curvatureBudget ww kk
  have he : (∑ j : Fin 400, |seriesWeight realCoefficient j / 80| * (frequency j / 80) ^ 2) =
      (∑ j ∈ Finset.range 400, |seriesWeight realCoefficient j| * frequency j ^ 2)/(80:ℝ)^3 := by
    rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<80)]
    ring
  rw [he]
  have hc := div_le_div_of_nonneg_right curvature_bound (by positivity : (0:ℝ) ≤ (80:ℝ)^3)
  rw [quad_eq_checked_accumulator, FapForest17.quad_checked] at hc
  exact hc.trans (by norm_num)

theorem trig_chord (a b z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    |trigF ((1-z)*a+z*b) - ((1-z)*trigF a+z*trigF b)| ≤
      10/2*(b-a)^2*z*(1-z) := by
  rw [trigF_eq]
  exact (trig_chord_error ww kk a b z hz).trans (by
    have hz0 := hz.1
    have hz1 := sub_nonneg.mpr hz.2
    gcongr <;> exact trig_curv)

theorem integral_abs_lower (f : ℝ → ℝ) (hf : Continuous f) (a b M : ℝ) (hab : a ≤ b)
    (herr : ∀ z ∈ Icc (0:ℝ) 1,
      |f ((1-z)*a+z*b)-((1-z)*f a+z*f b)| ≤ M/2*(b-a)^2*z*(1-z)) :
    (b-a)*|(f a+f b)/2| - M*(b-a)^3/12 ≤ ∫ u in a..b, |f u| := by
  let P : ℝ → ℝ := fun z => (1-z)*f a+z*f b
  let G : ℝ → ℝ := fun z => f ((1-z)*a+z*b)
  let E : ℝ → ℝ := fun z => M/2*(b-a)^2*z*(1-z)
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hG : Continuous G := hf.comp (by fun_prop)
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hPabs : (∫ z in (0:ℝ)..1, |P z|) ≤
      (∫ z in (0:ℝ)..1, |G z|) + ∫ z in (0:ℝ)..1, E z := by
    rw [← intervalIntegral.integral_add (hG.abs.intervalIntegrable 0 1) (hE.intervalIntegrable 0 1)]
    apply intervalIntegral.integral_mono_on zero_le_one (hP.abs.intervalIntegrable 0 1)
      ((hG.abs.add hE).intervalIntegrable 0 1)
    intro z hz
    have htri := abs_sub (G z) (G z-P z)
    rw [sub_sub_cancel] at htri
    change |P z| ≤ |G z|+E z
    have hh : |G z-P z| ≤ E z := herr z hz
    linarith only [htri,hh]
  have hPint : (∫ z in (0:ℝ)..1, P z) = (f a+f b)/2 := by
    rw [show P = (fun z => f a+(f b-f a)*z) by funext z; dsimp [P]; ring]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
    norm_num
    ring
  have hEint : (∫ z in (0:ℝ)..1, E z) = M*(b-a)^2/12 := by
    rw [show E = (fun z => M/2*(b-a)^2*(z-z^2)) by funext z; dsimp [E]; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_id, integral_pow]
    norm_num
    ring
  have hcmp := (intervalIntegral.abs_integral_le_integral_abs (f := P) zero_le_one).trans hPabs
  rw [hPint,hEint] at hcmp
  have heq : (∫ u in a..b, |f u|) = (b-a)*(∫ z in (0:ℝ)..1, |G z|) := by
    have hc := intervalIntegral.smul_integral_comp_mul_add
      (fun x : ℝ => |f x|) (a := (0:ℝ)) (b := (1:ℝ)) (b-a) a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hc
    rw [← hc]
    congr 1
    apply intervalIntegral.integral_congr
    intro z hz
    unfold G
    congr 2
    ring
  rw [heq]
  have hm := mul_le_mul_of_nonneg_left hcmp (sub_nonneg.mpr hab)
  linarith only [hm]

def chordQ (i : ℕ) : ℚ :=
  (5/512)*|(sampleQ i+sampleQ (i+1))/2| - 10*(5/512)^3/12-(5/512)/10^18

theorem chord_cell (i : ℕ) (hi : i+1 < 205) :
    (chordQ i : ℝ) ≤ ∫ u in (meshStep*(i:ℝ))..(meshStep*((i+1:ℕ):ℝ)), |trigF u| := by
  let a := meshStep*(i:ℝ)
  let b := meshStep*((i+1:ℕ):ℝ)
  have hh : b-a = meshStep := by dsimp [a,b]; push_cast; ring
  have hab : a ≤ b := by linarith [show 0 ≤ meshStep by norm_num]
  have hint := integral_abs_lower trigF contTrig a b 10 hab (trig_chord a b)
  rw [hh] at hint
  have e1 := RHFrontier.D13SourceSamples.sample_error_real i (by omega)
  have e2 := RHFrontier.D13SourceSamples.sample_error_real (i+1) hi
  change |trigF a - sampleR i| ≤ _ at e1
  change |trigF b - sampleR (i+1)| ≤ _ at e2
  have e3 : |(trigF a+trigF b)/2-(sampleR i+sampleR (i+1))/2| ≤ 1/10^18 := by
    rw [show (trigF a+trigF b)/2-(sampleR i+sampleR (i+1))/2 =
        ((trigF a-sampleR i)+(trigF b-sampleR (i+1)))/2 by ring,
      abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hs := (abs_add_le _ _).trans (add_le_add e1 e2)
    linarith
  have htri := abs_sub ((trigF a+trigF b)/2)
    ((trigF a+trigF b)/2-(sampleR i+sampleR (i+1))/2)
  rw [sub_sub_cancel] at htri
  have htri' : |(sampleR i+sampleR (i+1))/2| ≤
      |(trigF a+trigF b)/2|+1/10^18 := by linarith only [htri,e3]
  have h4 := mul_le_mul_of_nonneg_left htri'
    (by norm_num : 0 ≤ meshStep)
  have hhcast : (chordQ i : ℝ) =
      meshStep*|(sampleR i+sampleR (i+1))/2|-10*meshStep^3/12-meshStep/10^18 := by
    unfold chordQ sampleR
    push_cast
    rfl
  change _ ≤ ∫ u in a..b, _
  rw [hhcast]
  linarith only [hint,h4]

theorem chord_sum (m n : ℕ) (hmn : m ≤ n) (hn : n < 205) :
    ((∑ i ∈ Finset.Ico m n, chordQ i : ℚ):ℝ) ≤
      ∫ u in (meshStep*(m:ℝ))..(meshStep*(n:ℝ)), |trigF u| := by
  induction n with
  | zero => have : m = 0 := by omega
            subst m
            simp
  | succ n ih =>
    by_cases h : m = n+1
    · subst m
      simp
    have hmn' : m ≤ n := by omega
    rw [Finset.sum_Ico_succ_top hmn', Rat.cast_add]
    exact (add_le_add (ih hmn' (by omega)) (chord_cell n hn)).trans_eq
      (intervalIntegral.integral_add_adjacent_intervals
        (contTrig.abs.intervalIntegrable _ _) (contTrig.abs.intervalIntegrable _ _))

theorem F_abs_ge (u B : ℝ) (hu : u ∈ Icc (0:ℝ) B) :
    (1-(10/3)*(B/80)^2)*|trigF u| ≤ |F u| := by
  let z : ℝ := π*u/80
  have he : F u = sinc z^2*trigF u := by
    unfold F
    rw [inverseCosine_affineSpectrum_sinc fapNodes 80 (by decide),
      nodalPolynomial_eq_series]
    norm_num [z,trigF]
    ring
  have hz0 : 0 ≤ z := by dsimp [z]; exact div_nonneg (mul_nonneg pi_pos.le hu.1) (by norm_num)
  have hp : π^2 ≤ 10 := by nlinarith [pi_lt_d4, pi_pos]
  have hsu : u^2 ≤ B^2 := pow_le_pow_left₀ hu.1 hu.2 2
  have hz : z^2 ≤ 10*(B/80)^2 := by
    dsimp [z]
    have h1 := mul_le_mul hp hsu (sq_nonneg u) (by norm_num : (0:ℝ) ≤ 10)
    nlinarith only [h1]
  have hs : 1-z^2/6 ≤ sinc z := by
    by_cases h : z = 0
    · simp [h]
    · rw [sinc_of_ne_zero h]
      apply (le_div_iff₀ (lt_of_le_of_ne hz0 (Ne.symm h))).2
      nlinarith [sin_ge_sub_cube hz0]
  have hsq : 1-(10/3)*(B/80)^2 ≤ sinc z^2 := by
    nlinarith [sq_nonneg (sinc z - 1)]
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ sinc z^2 by positivity)]
  exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)

def massQ (m n : ℕ) : ℚ :=
    (1-(10/3)*((5/512)*n/80)^2)*(∑ i ∈ Finset.Ico m n, chordQ i)

theorem mass_from_quadrature (m n : ℕ) (hmn : m ≤ n) (hn : n ≤ 204) :
    (massQ m n : ℝ) ≤
      ∫ u in (meshStep*(m:ℝ))..(meshStep*(n:ℝ)), |F u| := by
  let B : ℝ := meshStep*(n:ℝ)
  have hn' : (n:ℝ) ≤ 204 := by exact_mod_cast hn
  have hb : B ≤ 2 := by dsimp [B]; norm_num [meshStep]; linarith
  have hb0 : 0 ≤ B := by dsimp [B]; positivity
  have hconst : 0 ≤ 1-(10/3)*(B/80)^2 := by
    nlinarith [pow_le_pow_left₀ hb0 hb 2]
  have hmnr : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hnn : meshStep*(m:ℝ) ≤ B := by dsimp [B]; gcongr
  have h := mul_le_mul_of_nonneg_left (chord_sum m n hmn (by omega)) hconst
  rw [← intervalIntegral.integral_const_mul] at h
  have he : (massQ m n : ℝ) =
      (1-(10/3)*(B/80)^2)*((∑ i ∈ Finset.Ico m n, chordQ i : ℚ):ℝ) := by
    unfold massQ
    push_cast
    rfl
  rw [he]
  apply h.trans
  apply intervalIntegral.integral_mono_on hnn
    ((contTrig.abs.const_mul _).intervalIntegrable (μ := volume) _ _)
    (contF.abs.intervalIntegrable (μ := volume) _ _)
  intro u hu
  have hm0 : 0 ≤ meshStep*(m:ℝ) := by positivity
  exact F_abs_ge u B (show u ∈ Icc (0:ℝ) B from ⟨hm0.trans hu.1,hu.2⟩)

theorem mass_1 : (7595/10000:ℝ) ≤ 2*∫ u in (0:ℝ)..(255/256:ℝ), |F u| := by
  have h := mass_from_quadrature 0 102 (by decide) (by decide)
  norm_num [meshStep] at h
  have q : (7595/10000:ℚ) ≤ 2*massQ 0 102 := by decide +kernel
  have qr := (Rat.cast_le (K := ℝ)).mpr q
  push_cast at qr
  linarith

theorem mass_2 : (78/100:ℝ) ≤ 2*∫ u in (0:ℝ)..(255/128:ℝ), |F u| := by
  have h1 := mass_from_quadrature 0 102 (by decide) (by decide)
  have h2 := mass_from_quadrature 102 204 (by decide) (by decide)
  norm_num [meshStep] at h1 h2
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (contF.abs.intervalIntegrable (μ := volume) 0 (255/256)) (contF.abs.intervalIntegrable (μ := volume) (255/256) (255/128))
  have q : (78/100:ℚ) ≤ 2*(massQ 0 102 + massQ 102 204) := by decide +kernel
  have qr := (Rat.cast_le (K := ℝ)).mpr q
  push_cast at qr
  linarith

#print axioms mass_1
#print axioms mass_2
end FixedFap
