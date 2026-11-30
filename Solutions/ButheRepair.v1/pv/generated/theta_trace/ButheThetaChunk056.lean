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
theorem b5001 : chunk 100 7995 5001 (4911695276364,669) = some (5014012828214,681) := by
  decide +kernel
#print axioms b5001
end ButheRepair.ThetaPV.Verified
