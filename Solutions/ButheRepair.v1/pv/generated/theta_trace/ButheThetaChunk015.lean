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
theorem b1301 : chunk 100 11695 1301 (1259096141450,211) = some (1338311570858,222) := by
  decide +kernel
#print axioms b1301
end ButheRepair.ThetaPV.Verified
