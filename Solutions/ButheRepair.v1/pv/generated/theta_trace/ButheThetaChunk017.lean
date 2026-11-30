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
theorem b1423 : chunk 1 11573 1423 (1345562206256,223) = some (1352822728744,224) := by
  decide +kernel
#print axioms b1423
end ButheRepair.ThetaPV.Verified
