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
theorem b9201 : chunk 100 3795 9201 (9080035170744,1140) = some (9180489223004,1151) := by
  decide +kernel
#print axioms b9201
end ButheRepair.ThetaPV.Verified
