/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Nodes.BRFourierInput.v1.Conclusions
import PopulationFrontierSourceFinal
import PopulationCanonicalData
import IEANTN.Nodes.PopulationFourierNorm.v1.Conclusions
set_option autoImplicit false
noncomputable section

/-- The canonical norm genuinely consumes the complete changed-source main
and its output-to-real-norm theorem. The copied input is definitionally exact. -/
theorem PopulationFourierNorm.v1.challenge_l1_bound
    (h : BRFourierInput.v1.norm_identity) : PopulationFourierNorm.v1.l1_bound := by
  unfold PopulationFourierNorm.v1.l1_bound
  rw [RHFrontier.Population.Canonical.affine_nodes_alias]
  exact RHFrontier.PopulationFFT.SourceFinal.source_first_actual_norm h


#print axioms PopulationFourierNorm.v1.challenge_l1_bound
