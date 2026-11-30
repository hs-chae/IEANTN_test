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
theorem b9801 : chunk 100 3195 9801 (9702819694098,1208) = some (9813156276966,1220) := by
  decide +kernel
#print axioms b9801
end ButheRepair.ThetaPV.Verified
