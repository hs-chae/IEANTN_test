/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import BRNormPoisson
import IEANTN.Nodes.BRFourierInput.v1.Conclusions

/-- The literal registered general norm identity, with no numerical or
literature premise. The node's separate counting input is unchanged. -/
theorem BRFourierInput.v1.challenge_norm_identity : BRFourierInput.v1.norm_identity :=
  RHFrontier.BRNorm.prove_BR_norm

#print axioms BRFourierInput.v1.challenge_norm_identity
