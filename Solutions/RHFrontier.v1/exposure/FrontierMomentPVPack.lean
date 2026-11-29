/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import FapMomentSourceFinal
set_option autoImplicit false
namespace RHFrontier.Exposure
open RHFrontier.Moments

theorem source_moment_caps :
    qFullMoment 2 RH080Next.FapPV.Data.affineNodes 80 ≤ (241 : ℚ) / 1000 ∧
      (1 : ℚ) / 8 ≤ qFullMoment 4 RH080Next.FapPV.Data.affineNodes 80 ∧
      qAbsoluteMomentUpper 6 RH080Next.FapPV.Data.affineNodes 80 ≤ (3 : ℚ) / 25 := by
  exact RHFrontier.FapMomentPV.source_first_rational_caps

#print axioms source_moment_caps
end RHFrontier.Exposure
