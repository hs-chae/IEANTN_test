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
theorem b8601 : chunk 100 4395 8601 (8452642990704,1071) = some (8570503216068,1084) := by
  decide +kernel
#print axioms b8601
end ButheRepair.ThetaPV.Verified
