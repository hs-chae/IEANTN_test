/- Generic composition of actual source-derived statistics. Numerical and source
execution providers are separate obligations; this file assumes no new output. -/
import SynergyAnalytic.MassMomentTransfer
import SynergyAnalytic.MomentPNTTransfer

namespace SynergyAnalytic
open Real Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000
noncomputable section

def vectorMassEnvelope (U M L : ℝ) : ℝ :=
  (223 * U + (L - 300) * M) / (L - 77)

theorem finiteCoefficient_vector_mass_future {w D : Nat → ℝ} {n : Nat}
    {U M L : ℝ} (weights : ∀ i < n, 0 ≤ w i)
    (slopes : ∀ i < n, 77 ≤ D i ∧ D i ≤ 163)
    (checked : unpairedCoefficient w D n 300 ≤ U)
    (mass : totalMass w n ≤ M) (future : 300 ≤ L) :
    finiteCoefficient w D n L ≤ vectorMassEnvelope U M L := by
  have source := unpaired_mass_forward (d := 77) (K := 300) (L := L) weights
    (fun i hi => ⟨by linarith [(slopes i hi).1], (slopes i hi).1,
      by linarith [(slopes i hi).2]⟩) (by linarith) future
  have paired := paired_le_unpaired (w := w) (D := D) (n := n) (L := L) weights
    (fun i hi => ⟨by linarith [(slopes i hi).1], by linarith [(slopes i hi).2]⟩)
  apply paired.trans (source.trans _)
  unfold vectorMassEnvelope
  apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ L - 77)
  have first := mul_le_mul_of_nonneg_left checked (by norm_num : (0 : ℝ) ≤ 300 - 77)
  have second := mul_le_mul_of_nonneg_left mass (sub_nonneg.mpr future)
  norm_num only [show (300 : ℝ) - 77 = 223 by norm_num] at first ⊢
  exact add_le_add first second

theorem massForward_difference {C M L : ℝ} (future : 330 ≤ L) :
    massForwardEnvelope C M L - contractionFactor L * C =
      (L - 330) / (L - 77) * (M - 253 * C / (330 * (1 - 1 / 100000000))) := by
  have denominator : L - 77 ≠ 0 := by linarith
  unfold massForwardEnvelope contractionFactor
  field_simp
  ring

theorem massForward_strict_contraction {C M L : ℝ} (future : 330 < L)
    (mass : M < 253 * C / (330 * (1 - 1 / 100000000))) :
    massForwardEnvelope C M L < contractionFactor L * C := by
  have factor : 0 < (L - 330) / (L - 77) := div_pos (by linarith) (by linarith)
  have negative := mul_neg_of_pos_of_neg factor (sub_neg.mpr mass)
  rw [← massForward_difference future.le] at negative
  exact sub_neg.mp negative

theorem finitePNTCoefficient_strict {A B L : ℝ} (bound : A < B) :
    finitePNTCoefficient A L < finitePNTCoefficient B L := by
  unfold finitePNTCoefficient
  nlinarith

theorem rationalHeightCoefficient_eq (C L : ℝ) :
    rationalHeightCoefficient C L = finitePNTCoefficient (contractionFactor L * C) L := by
  unfold rationalHeightCoefficient finitePNTCoefficient momentTail
  ring

theorem source_mass_profile_strict {L : ℝ} (future : 330 < L) :
    finitePNTCoefficient
      (massForwardEnvelope (8433850764 / 1000000000000)
        (6330434505 / 1000000000000) L) L <
      rationalHeightCoefficient (8433850764 / 1000000000000) L := by
  rw [rationalHeightCoefficient_eq]
  apply finitePNTCoefficient_strict
  exact massForward_strict_contraction future (by norm_num)

theorem source_mass_profile_400 :
    finitePNTCoefficient
      (massForwardEnvelope (8433850764 / 1000000000000)
        (6330434505 / 1000000000000) 400) 400 ≤ 7984699 / 1000000000 := by
  norm_num [finitePNTCoefficient, massForwardEnvelope, momentTail]

theorem source_vector_mass_profile_330 :
    finitePNTCoefficient
      (vectorMassEnvelope (8724268952 / 1000000000000)
        (6330434505 / 1000000000000) 330) 330 ≤ 8448210 / 1000000000 := by
  norm_num [finitePNTCoefficient, vectorMassEnvelope, momentTail]

#print axioms finiteCoefficient_vector_mass_future
#print axioms massForward_difference
#print axioms massForward_strict_contraction
#print axioms finitePNTCoefficient_strict
#print axioms rationalHeightCoefficient_eq
#print axioms source_mass_profile_strict
#print axioms source_mass_profile_400
#print axioms source_vector_mass_profile_330
end
end SynergyAnalytic
