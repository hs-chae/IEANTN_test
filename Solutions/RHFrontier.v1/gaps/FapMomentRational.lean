/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import AffineEvenMoments
import FapAffineData

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
/-! Kernel-only finite rational comparisons for the original Fap input.
These arithmetic leaves do not establish source correspondence or executable
correctness. The source-first C chain must consume its own run-linked output
integers through these exact output bounds. -/
namespace RHFrontier.MomentCertificates
open RHFrontier.Moments


theorem signed_second_source_bound :
    qFullMoment 2 RH080Next.FapPV.Data.affineNodes 80 ≤
      (24097054823626 : ℚ) / 100000000000000 := by
  decide +kernel

theorem signed_fourth_source_bound :
    (12606933720564 : ℚ) / 100000000000000 ≤
      qFullMoment 4 RH080Next.FapPV.Data.affineNodes 80 := by
  decide +kernel

theorem absolute_sixth_source_bound :
    qAbsoluteMomentUpper 6 RH080Next.FapPV.Data.affineNodes 80 ≤
      (10967102019662 : ℚ) / 100000000000000 := by
  decide +kernel

#print axioms signed_second_source_bound
#print axioms signed_fourth_source_bound
#print axioms absolute_sixth_source_bound
end RHFrontier.MomentCertificates
