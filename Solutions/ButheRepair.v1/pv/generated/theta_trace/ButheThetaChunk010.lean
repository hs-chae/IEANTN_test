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
theorem b1001 : chunk 8 11995 1001 (956245250468,168) = some (956245250468,168) := by
  decide +kernel
#print axioms b1001
end ButheRepair.ThetaPV.Verified
