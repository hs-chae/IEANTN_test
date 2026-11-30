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
theorem b5901 : chunk 100 7095 5901 (5832465644596,776) = some (5893297366858,783) := by
  decide +kernel
#print axioms b5901
end ButheRepair.ThetaPV.Verified
