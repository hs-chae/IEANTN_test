/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import BinaryLCM.ReferenceData
import BinaryLCM.Math

namespace BinaryLCM

theorem reference_extent : reference.length = 454 ∧ reference.getLast? = some 90281 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem reference_checked : check 3273 89693 reference = true := by
  decide +kernel

/-- Specialize to the list read from machine memory using its proven output equality. -/
theorem returned_checked {returned : List ℕ} (h : returned = reference) :
    check 3273 89693 returned = true :=
  h ▸ reference_checked

end BinaryLCM
