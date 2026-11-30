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
theorem b10401 : chunk 100 2595 10401 (10311355306376,1274) = some (10403906888070,1284) := by
  decide +kernel
#print axioms b10401
end ButheRepair.ThetaPV.Verified
