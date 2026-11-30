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
theorem b301 : chunk 100 12695 301 (277025007814,62) = some (370733167530,78) := by
  decide +kernel
#print axioms b301
end ButheRepair.ThetaPV.Verified
