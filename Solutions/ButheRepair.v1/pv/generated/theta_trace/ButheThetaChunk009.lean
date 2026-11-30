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
theorem b901 : chunk 100 12095 901 (860229545260,154) = some (956245250468,168) := by
  decide +kernel
#print axioms b901
end ButheRepair.ThetaPV.Verified
