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
theorem b2 : chunk 99 12994 2 (0,0) = some (83728389106,25) := by
  decide +kernel
#print axioms b2
end ButheRepair.ThetaPV.Verified
