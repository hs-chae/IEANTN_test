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
theorem b1201 : chunk 100 11795 1201 (1152117358390,196) = some (1259096141450,211) := by
  decide +kernel
#print axioms b1201
end ButheRepair.ThetaPV.Verified
