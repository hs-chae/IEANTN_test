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
theorem b4701 : chunk 100 8295 4701 (4614593446574,634) = some (4716198697062,646) := by
  decide +kernel
#print axioms b4701
end ButheRepair.ThetaPV.Verified
