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
theorem b401 : chunk 100 12595 401 (370733167530,78) = some (474554436880,95) := by
  decide +kernel
#print axioms b401
end ButheRepair.ThetaPV.Verified
