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
theorem b6301 : chunk 100 6695 6301 (6207381764904,819) = some (6338723033156,834) := by
  decide +kernel
#print axioms b6301
end ButheRepair.ThetaPV.Verified
