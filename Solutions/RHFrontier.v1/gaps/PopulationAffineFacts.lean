/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationAffineData
import ScalarInputBounds
import ScalarPositiveArea
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
noncomputable section
open Real Set MeasureTheory
namespace RHFrontier.Population
open RH080Next.Explicit RH080Next.Primal RH080Next.ScalarInputBounds
open RH080Next.ScalarPositiveArea

/-! Exact kernel input refinements for the changed population witness.
These arithmetic input facts are not independently called source-first PV.
The Fourier norm must come from the actual changed-source execution. -/
def qF0 (nodes : List ℚ) (m : ℕ) : ℚ :=
  (nodes.getD 0 0 + 2 * ∑ j ∈ Finset.Ico 1 (nodes.length - 1), nodes.getD j 0) / m

def qV1 (nodes : List ℚ) (m : ℕ) : ℚ :=
  2 * m * (|nodes.getD 1 0 - nodes.getD 0 0| +
    (∑ j ∈ Finset.Ico 1 (nodes.length - 1),
      |nodes.getD (j+1) 0 - 2 * nodes.getD j 0 + nodes.getD (j-1) 0|) +
    |nodes.getD (nodes.length-1) 0 - nodes.getD (nodes.length-2) 0|)

theorem qF0_cast (nodes : List ℚ) (m : ℕ) : (qF0 nodes m : ℝ) = nodalF0 nodes m := by
  unfold qF0 nodalF0 node
  push_cast
  rfl

theorem qV1_cast (nodes : List ℚ) (m : ℕ) : (qV1 nodes m : ℝ) = nodalV1 nodes m := by
  unfold qV1 nodalV1 node
  push_cast
  rfl

theorem encoded_length : Data.encoded.length = 400 := by
  decide +kernel

theorem nodes_length : Data.nodes.length = 400 := by
  simp [Data.nodes, encoded_length]

theorem affineNodes_length : Data.affineNodes.length = 401 := by
  simp [Data.affineNodes, nodes_length]

theorem terminal_zero : node Data.affineNodes 400 = 0 := by
  unfold node Data.affineNodes
  rw [← nodes_length]
  rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  norm_num

theorem qF0_lower : (18484354 / 10000000 : ℚ) ≤ qF0 Data.affineNodes 80 := by
  decide +kernel

theorem qMass_upper : qMassA0 Data.affineNodes 80 ≤ 2 := by
  decide +kernel

theorem qV0_upper : qV0 Data.affineNodes ≤ 10 := by
  decide +kernel

theorem qV1_upper : qV1 Data.affineNodes 80 ≤ 50 := by
  decide +kernel

theorem qLeak_upper : qPositiveArea Data.affineNodes 80 ≤ (167367 / 10000000 : ℚ) := by
  decide +kernel

theorem encoded_amplitude_bound : Data.affineNodes.all
    (fun a => decide (|a| ≤ (498767 / 500000 : ℚ))) = true := by
  decide +kernel

theorem real_scalar_caps :
    (18484354 / 10000000 : ℝ) ≤ nodalF0 Data.affineNodes 80 ∧
    nodalMassA0 Data.affineNodes 80 ≤ 2 ∧ nodalV0 Data.affineNodes ≤ 10 ∧
    nodalV1 Data.affineNodes 80 ≤ 50 ∧
    IEANTN.CMSFunctional.positiveLeak (affineSpectrum Data.affineNodes 80) ≤
      (167367 / 10000000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← qF0_cast]
    have h := (Rat.cast_le (K := ℝ)).mpr qF0_lower
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · rw [← qMassA0_cast]
    exact_mod_cast qMass_upper
  · rw [← qV0_cast]
    exact_mod_cast qV0_upper
  · rw [← qV1_cast]
    exact_mod_cast qV1_upper
  · rw [positiveLeak_affineSpectrum_eq_nodalPositiveArea Data.affineNodes 80
      (by rw [affineNodes_length]; norm_num) (by norm_num)
      (by rw [affineNodes_length]; norm_num)
      (by rw [affineNodes_length]; exact terminal_zero)]
    rw [← qPositiveArea_cast]
    have h := (Rat.cast_le (K := ℝ)).mpr qLeak_upper
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

theorem window_amplitude_bound (v : ℝ) :
    |affineSpectrum Data.affineNodes 80 v| ≤ (498767 / 500000 : ℝ) := by
  apply affineSpectrum_abs_le _ _ _ (by rw [affineNodes_length]; norm_num)
    (by norm_num)
  intro j hj
  have hall : ∀ a ∈ Data.affineNodes, |a| ≤ (498767 / 500000 : ℚ) := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using encoded_amplitude_bound
  have h := node_abs_bound Data.affineNodes (498767 / 500000) hall j (by omega)
  convert h using 1
  norm_num

theorem population_denominator_lower :
    (17814886 / 10000000 : ℝ) ≤ nodalF0 Data.affineNodes 80 -
      4 * IEANTN.CMSFunctional.positiveLeak (affineSpectrum Data.affineNodes 80) := by
  obtain ⟨hF, hA, hV0, hV1, hJ⟩ := real_scalar_caps
  linarith

#print axioms qF0_cast
#print axioms qV1_cast
#print axioms encoded_length
#print axioms nodes_length
#print axioms affineNodes_length
#print axioms terminal_zero
#print axioms qF0_lower
#print axioms qMass_upper
#print axioms qV0_upper
#print axioms qV1_upper
#print axioms qLeak_upper
#print axioms encoded_amplitude_bound
#print axioms real_scalar_caps
#print axioms window_amplitude_bound
#print axioms population_denominator_lower
end RHFrontier.Population
