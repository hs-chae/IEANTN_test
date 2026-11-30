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
theorem b4901 : chunk 100 8095 4901 (4784084149372,654) = some (4911695276364,669) := by
  decide +kernel
#print axioms b4901
end ButheRepair.ThetaPV.Verified
