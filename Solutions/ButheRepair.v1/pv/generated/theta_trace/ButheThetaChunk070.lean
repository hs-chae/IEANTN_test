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
theorem b6401 : chunk 100 6595 6401 (6338723033156,834) = some (6408907268936,842) := by
  decide +kernel
#print axioms b6401
end ButheRepair.ThetaPV.Verified
