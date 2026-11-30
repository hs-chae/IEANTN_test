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
theorem b3001 : chunk 100 9995 3001 (2932359166866,430) = some (3028620289162,442) := by
  decide +kernel
#print axioms b3001
end ButheRepair.ThetaPV.Verified
