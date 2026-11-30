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
theorem b5301 : chunk 100 7695 5301 (5193690541200,702) = some (5279543717410,712) := by
  decide +kernel
#print axioms b5301
end ButheRepair.ThetaPV.Verified
