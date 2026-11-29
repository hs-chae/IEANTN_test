/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FapMomentRational
set_option autoImplicit false
namespace RHFrontier.FapMomentControl
open RHFrontier.Moments

/-- Matched kernel-only control for the new moment layer. It shares the exact
input, three rational enclosures and final caps with the source-first route.
Other FFT/scalar layers of a final ANT consumer are outside this control. -/
theorem kernel_only_rational_caps :
    qFullMoment 2 RH080Next.FapPV.Data.affineNodes 80 ≤ (241 : ℚ) / 1000 ∧
      (1 : ℚ) / 8 ≤ qFullMoment 4 RH080Next.FapPV.Data.affineNodes 80 ∧
      qAbsoluteMomentUpper 6 RH080Next.FapPV.Data.affineNodes 80 ≤ (3 : ℚ) / 25 := by
  exact ⟨le_trans RHFrontier.MomentCertificates.signed_second_source_bound (by norm_num),
    le_trans (by norm_num) RHFrontier.MomentCertificates.signed_fourth_source_bound,
    le_trans RHFrontier.MomentCertificates.absolute_sixth_source_bound (by norm_num)⟩

#print axioms kernel_only_rational_caps
end RHFrontier.FapMomentControl
