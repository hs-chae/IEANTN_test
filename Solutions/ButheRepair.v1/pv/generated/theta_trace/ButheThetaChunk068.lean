/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaTrace
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ButheRepair.ThetaPV.Verified
open Execution
theorem b6201 : chunk 100 6795 6201 (6093757377866,806) = some (6207381764904,819) := by
  decide +kernel
#print axioms b6201
end ButheRepair.ThetaPV.Verified
