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
theorem b5201 : chunk 100 7795 5201 (5108025514962,692) = some (5193690541200,702) := by
  decide +kernel
#print axioms b5201
end ButheRepair.ThetaPV.Verified
