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
theorem b11201 : chunk 100 1795 11201 (11072964608402,1356) = some (11166254880692,1366) := by
  decide +kernel
#print axioms b11201
end ButheRepair.ThetaPV.Verified
