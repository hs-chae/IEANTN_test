/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FapMomentExecution
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace RHFrontier.FapMomentPV

theorem actual_lower_four :
    Execution.call 10000 "moment_lower_four" [] = some 12606933720564 := by
  decide +kernel

#print axioms actual_lower_four
end RHFrontier.FapMomentPV
