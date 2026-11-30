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
theorem b6001 : chunk 100 6995 6001 (5893297366858,783) = some (5997795303746,795) := by
  decide +kernel
#print axioms b6001
end ButheRepair.ThetaPV.Verified
