/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier source-first numerical team
-/
import D13Samples
import FapSourceBufferProjection
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Real
open RH080Next.FFT RH080Next.FFT.IntegerModel RH080Next.Primal.FapFFTKernel
namespace RHFrontier.D13SourceSamples
open RHFrontier.FapSourceBuffer

def indices : List Nat := List.ofFn (fun i : Fin 205 => 16*i.val)

theorem indices_inside : ∀k ∈ indices, k < 131072 := by
  intro k hk
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
  have hi := i.isLt
  omega

theorem kernel_projection_eq_samples : kernelProjection indices = FixedFap.sampleWords := by
  simp only [kernelProjection,indices,List.map_ofFn]
  exact FixedFap.checked_samples

theorem actual_samples : SourceProjection indices FixedFap.sampleWords := by
  rw [←kernel_projection_eq_samples]
  exact actual_source_projection indices indices_inside

theorem source_word_eq {words : List Int} (actual : SourceProjection indices words)
    (i : Nat) (hi : i < 205) :
    (FapForest17.output.getD (16*i) (0,0)).1 = words.getD i 0 := by
  have equal : words = FixedFap.sampleWords :=
    (source_projection_value actual indices_inside).trans kernel_projection_eq_samples
  rw [equal]
  exact FixedFap.sampleWord_eq i hi

def sourceSampleR (words : List Int) (i : Nat) : ℝ :=
  (((words.getD i 0 : ℚ)/(80*10^36) : ℚ) : ℝ)

/-- Mathematical sample enclosure consuming the actual C-buffer projection.
The underlying205 finite table checks remain kernel postprocessing; this is not
execution of a new C program checking those205 inequalities. -/
theorem source_sample_error {words : List Int} (actual : SourceProjection indices words)
    (i : Nat) (hi : i < 205) :
    |FixedFap.trigF (FixedFap.meshStep*i)-sourceSampleR words i| ≤ (1/10^18:ℝ) := by
  have hidx : 16*i < 131072 := by omega
  have herr := FapForest17.sample_error (input_mass_le 131072 (by norm_num)) (16*i) hidx
  have hr := (Complex.abs_re_le_norm _).trans herr
  rw [Complex.sub_re, actual_dft_re 131072 (16*i) (by norm_num)] at hr
  have hm : (FixedFap.meshStep*(i:ℝ))/80 = ((16*i:Nat):ℝ)/((131072:Nat):ℝ) := by
    push_cast
    ring
  have he : (decode (FapForest17.output.getD (16*i) (0,0))).re =
      80 * sourceSampleR words i := by
    unfold decode sourceSampleR
    dsimp only
    rw [source_word_eq actual i hi]
    push_cast
    norm_num [RH080Next.FFT.IntegerModel.unit]
    ring
  rw [he, ←hm] at hr
  unfold FixedFap.trigF
  rw [show cosineSeries 400 realCoefficient (FixedFap.meshStep*(i:ℝ)/80)/80-sourceSampleR words i =
    -(80*sourceSampleR words i-cosineSeries 400 realCoefficient (FixedFap.meshStep*(i:ℝ)/80))/80 by ring,
    abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<80)]
  exact (div_le_div_of_nonneg_right hr (by norm_num)).trans (by norm_num)

/-- The locked205-value vector is an actual source-buffer projection, and the
public mathematical enclosure consumes that source-linked vector. -/
theorem sample_error_real (i : Nat) (hi : i < 205) :
    |FixedFap.trigF (FixedFap.meshStep*i)-FixedFap.sampleR i| ≤ (1/10^18:ℝ) :=
  source_sample_error actual_samples i hi

#print axioms indices_inside
#print axioms kernel_projection_eq_samples
#print axioms actual_samples
#print axioms source_word_eq
#print axioms source_sample_error
#print axioms sample_error_real
end RHFrontier.D13SourceSamples
