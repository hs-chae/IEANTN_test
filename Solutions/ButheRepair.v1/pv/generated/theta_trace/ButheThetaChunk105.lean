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
theorem b9901 : chunk 100 3095 9901 (9813156276966,1220) = some (9895991227520,1229) := by
  decide +kernel
#print axioms b9901
end ButheRepair.ThetaPV.Verified
