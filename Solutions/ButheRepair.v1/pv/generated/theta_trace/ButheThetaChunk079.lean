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
theorem b7301 : chunk 100 5695 7301 (7186656637694,930) = some (7266766833048,939) := by
  decide +kernel
#print axioms b7301
end ButheRepair.ThetaPV.Verified
