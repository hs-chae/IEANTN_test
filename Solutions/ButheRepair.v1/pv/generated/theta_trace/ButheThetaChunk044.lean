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
theorem b3801 : chunk 100 9195 3801 (3729280202148,528) = some (3820091723682,539) := by
  decide +kernel
#print axioms b3801
end ButheRepair.ThetaPV.Verified
