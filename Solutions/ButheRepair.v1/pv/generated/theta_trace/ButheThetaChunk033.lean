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
theorem b2701 : chunk 100 10295 2701 (2638179427614,393) = some (2749040097320,407) := by
  decide +kernel
#print axioms b2701
end ButheRepair.ThetaPV.Verified
