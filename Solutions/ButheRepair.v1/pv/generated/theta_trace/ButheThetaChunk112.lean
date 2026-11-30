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
theorem b10601 : chunk 100 2395 10601 (10478016570056,1292) = some (10589290108278,1304) := by
  decide +kernel
#print axioms b10601
end ButheRepair.ThetaPV.Verified
