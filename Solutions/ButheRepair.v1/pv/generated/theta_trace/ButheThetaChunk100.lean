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
theorem b9401 : chunk 100 3595 9401 (9281064582870,1162) = some (9418368629116,1177) := by
  decide +kernel
#print axioms b9401
end ButheRepair.ThetaPV.Verified
