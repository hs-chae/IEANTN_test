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
theorem b1901 : chunk 100 11095 1901 (1841326292668,290) = some (1939839170578,303) := by
  decide +kernel
#print axioms b1901
end ButheRepair.ThetaPV.Verified
