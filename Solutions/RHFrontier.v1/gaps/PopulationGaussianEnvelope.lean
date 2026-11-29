/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import PopulationAffineConsumers
set_option autoImplicit false
noncomputable section
namespace RHFrontier.Population

/-- Limiting Gaussian coefficient. Its published conditional provider requires
an additional positive epsilon; this scalar is not asserted attained. -/
def gaussianLeading (α : ℝ) : ℝ := (20582561296 / 24680948495 : ℝ) * (1 + 2 * α)

def oldCombinedEnvelope (α ε : ℝ) : ℝ := min (oldEnvelope α) (gaussianLeading α + ε)
def updatedCombinedEnvelope (α ε : ℝ) : ℝ :=
  min (oldCombinedEnvelope α ε) (populationLine α)

theorem gaussian_above_w4 (α : ℝ) (hα : (1 / 5 : ℝ) ≤ α) :
    RH080Next.PopulationEnvelope.w4 α < gaussianLeading α := by
  dsimp [RH080Next.PopulationEnvelope.w4, gaussianLeading]
  nlinarith

theorem line_lt_combined_iff (α ε : ℝ) (hε : 0 ≤ ε) :
    populationLine α < oldCombinedEnvelope α ε ↔
      (92738255 / 385757839 : ℝ) < α ∧ α < (5436 / 1597 : ℝ) := by
  constructor
  · intro h
    exact (line_lt_old_iff α).mp (h.trans_le (min_le_left _ _))
  · rintro ⟨hlo, hhi⟩
    have hOld := (line_lt_old_iff α).mpr ⟨hlo, hhi⟩
    have hα : (1 / 5 : ℝ) ≤ α := by linarith
    apply lt_min hOld
    have hW := hOld.trans_le (min_le_left _ _)
    have hG := gaussian_above_w4 α hα
    linarith

theorem updated_combined_strict (α ε : ℝ) (hε : 0 ≤ ε)
    (hlo : (92738255 / 385757839 : ℝ) < α) (hhi : α < (5436 / 1597 : ℝ)) :
    updatedCombinedEnvelope α ε < oldCombinedEnvelope α ε := by
  exact (min_le_right _ _).trans_lt ((line_lt_combined_iff α ε hε).mpr ⟨hlo, hhi⟩)

end RHFrontier.Population

#print axioms RHFrontier.Population.gaussian_above_w4
#print axioms RHFrontier.Population.line_lt_combined_iff
#print axioms RHFrontier.Population.updated_combined_strict
