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
theorem b11401 : chunk 100 1595 11401 (11259626862994,1376) = some (11362439539196,1387) := by
  decide +kernel
#print axioms b11401
end ButheRepair.ThetaPV.Verified
