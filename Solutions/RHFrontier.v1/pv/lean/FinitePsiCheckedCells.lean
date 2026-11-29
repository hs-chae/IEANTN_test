/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiCheckModel
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace RHFrontier.FinitePsiPV.CheckModel

theorem all_endpoint_cells_checked : checkLoop 11999 2 (0, 0) = true := by
  decide +kernel

#print axioms all_endpoint_cells_checked
end RHFrontier.FinitePsiPV.CheckModel
