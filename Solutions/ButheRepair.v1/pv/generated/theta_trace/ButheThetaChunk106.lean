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
theorem b10001 : chunk 100 2995 10001 (9895991227520,1229) = some (9997369826564,1240) := by
  decide +kernel
#print axioms b10001
end ButheRepair.ThetaPV.Verified
