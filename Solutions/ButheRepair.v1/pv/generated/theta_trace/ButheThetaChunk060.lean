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
theorem b5401 : chunk 100 7595 5401 (5279543717410,712) = some (5391372155648,725) := by
  decide +kernel
#print axioms b5401
end ButheRepair.ThetaPV.Verified
