/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FiniteAnchorSource
import FiniteAnchorNumerics

namespace RHFrontier.FiniteAnchorPV
open GoldbachDirect

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The exact checked input is the complete text of the selected C translation unit. -/
def translationUnit : String := include_str ".." / "finite_anchor.c"

theorem source_file_identity : translationUnit = source := by
  decide +kernel

/-- Source correspondence and the first function result in the project evaluator.
The other four output words, the mathematical application and physical I/O are separate. -/
theorem translation_unit_count :
    Correspondence.SourceSyntaxCorresponds translationUnit program ∧
    Execution.call 10000 "anchor_prime_count" [] = some 384 := by
  rw [source_file_identity]
  exact ⟨actual_source_syntax, actual_prime_count⟩

#print axioms source_file_identity
#print axioms translation_unit_count
end RHFrontier.FiniteAnchorPV
