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
theorem b8201 : chunk 100 4795 8201 (8064138698738,1028) = some (8190398163646,1042) := by
  decide +kernel
#print axioms b8201
end ButheRepair.ThetaPV.Verified
