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
theorem b10201 : chunk 100 2795 10201 (10108074502470,1252) = some (10200428318452,1262) := by
  decide +kernel
#print axioms b10201
end ButheRepair.ThetaPV.Verified
