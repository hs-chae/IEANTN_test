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
theorem b4401 : chunk 100 8595 4401 (4319776909736,599) = some (4412188242878,610) := by
  decide +kernel
#print axioms b4401
end ButheRepair.ThetaPV.Verified
