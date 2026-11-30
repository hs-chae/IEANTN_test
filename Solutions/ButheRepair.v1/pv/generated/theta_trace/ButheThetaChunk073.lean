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
theorem b6701 : chunk 100 6295 6701 (6593617421524,863) = some (6699420402430,875) := by
  decide +kernel
#print axioms b6701
end ButheRepair.ThetaPV.Verified
