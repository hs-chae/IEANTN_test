/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiEndpointExecution
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace RHFrontier.FinitePsiEndpointPV

theorem actual_endpoint_check :
    Execution.call 30000 "psi_check_endpoint_cells" [] = some 0 := by
  decide +kernel

#print axioms actual_endpoint_check
end RHFrontier.FinitePsiEndpointPV
