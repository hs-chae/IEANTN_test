/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButhePackedMoments
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
/-- Kernel numerical benchmark for the planned provider, not source-first PV. -/
theorem ButhePackedBenchLast_result :
    ButheRepair.PackedMoments.packedSummary 9999751 250 = 1500000149998579 := by
  decide +kernel
#print axioms ButhePackedBenchLast_result
