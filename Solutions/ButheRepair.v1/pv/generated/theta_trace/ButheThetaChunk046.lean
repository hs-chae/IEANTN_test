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
theorem b4001 : chunk 100 8995 4001 (3911145339674,550) = some (4035725342586,565) := by
  decide +kernel
#print axioms b4001
end ButheRepair.ThetaPV.Verified
