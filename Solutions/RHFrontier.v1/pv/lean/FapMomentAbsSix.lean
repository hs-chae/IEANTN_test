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

theorem actual_abs_six :
    Execution.call 10000 "moment_abs_upper_six" [] = some 10967102019662 := by
  decide +kernel

#print axioms actual_abs_six
end RHFrontier.FapMomentPV
