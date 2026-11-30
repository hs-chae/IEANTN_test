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
theorem b3701 : chunk 100 9295 3701 (3630528084632,516) = some (3729280202148,528) := by
  decide +kernel
#print axioms b3701
end ButheRepair.ThetaPV.Verified
