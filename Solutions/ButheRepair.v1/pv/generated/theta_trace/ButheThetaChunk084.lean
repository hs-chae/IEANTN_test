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
theorem b7801 : chunk 100 5195 7801 (7695668163238,987) = some (7785356153052,997) := by
  decide +kernel
#print axioms b7801
end ButheRepair.ThetaPV.Verified
