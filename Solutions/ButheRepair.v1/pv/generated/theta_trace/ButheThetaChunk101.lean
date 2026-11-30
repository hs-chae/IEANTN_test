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
theorem b9501 : chunk 100 3495 9501 (9418368629116,1177) = some (9482512292956,1184) := by
  decide +kernel
#print axioms b9501
end ButheRepair.ThetaPV.Verified
