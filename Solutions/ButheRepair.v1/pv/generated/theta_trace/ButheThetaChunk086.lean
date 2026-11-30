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
theorem b8001 : chunk 100 4995 8001 (7875150264306,1007) = some (7974084963158,1018) := by
  decide +kernel
#print axioms b8001
end ButheRepair.ThetaPV.Verified
