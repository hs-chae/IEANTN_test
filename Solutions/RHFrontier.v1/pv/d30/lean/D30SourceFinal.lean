/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier contributors
-/
import Psi2Certificate

set_option autoImplicit false

/-! Named API for the posthoc-completed D30 source-first numerical program.

The imported theorem consumes the actual scalar C AST execution, the independent
source grammar, all 120 checked source blocks and the actual Chebyshev consumer.
The optional tighter kernel-only model estimate is deliberately not imported.
The original controlled-exposure outcome remains unchanged.
-/

namespace RHFrontier.D30.Source

theorem source_correspondence :
    GoldbachDirect.Correspondence.SourceSyntaxCorresponds
      Psi2.Source.source Psi2.Source.program :=
  Psi2.Verified.actual_source_and_bound.1

theorem main_output :
    RH080Next.ScalarHost.mainOutput Psi2.Source.program
      (fun name => Psi2.Run.call 13000 name []) = some [0] :=
  Psi2.Verified.actual_source_and_bound.2.1

theorem psi_08032351 {x : ℝ} (hx : 101 ≤ x) (hX : x < 12001) :
    |Chebyshev.psi x - x| ≤ (8032351 / 10000000 : ℝ) * Real.sqrt x :=
  Psi2.Verified.actual_source_and_bound.2.2 x hx hX

end RHFrontier.D30.Source
