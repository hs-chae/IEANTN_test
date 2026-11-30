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
theorem b11701 : chunk 100 1295 11701 (11521545042374,1404) = some (11605888548834,1413) := by
  decide +kernel
#print axioms b11701
end ButheRepair.ThetaPV.Verified
