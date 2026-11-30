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
theorem b11901 : chunk 100 1095 11901 (11718439882574,1425) = some (11840485572386,1438) := by
  decide +kernel
#print axioms b11901
end ButheRepair.ThetaPV.Verified
