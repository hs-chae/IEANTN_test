/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiBudgets
import FinitePsiPrefixBounds
import FinitePsiEndpointCells
import FiniteLogBounds
set_option autoImplicit false
namespace RHFrontier.FinitePsiPV.KernelControl
open Real CheckModel

/-- The identical finite mathematical conclusion with the source-provenance
layer omitted. Exact prime powers, log errors and every real cell are proved. -/
theorem kernel_only_psi_08033 {x : ℝ} (hx : 101 ≤ x) (hX : x ≤ 12000) :
    |Chebyshev.psi x - x| ≤ (8033 / 10000 : ℝ) * sqrt x := by
  apply RHFrontier.PNT.psi_08033_from_milli_endpoints (A := 101) (B := 12000)
    lower upper leftMilli rightMilli ?_ all_checked_budgets hx hX
  intro n _ hn
  exact RHFrontier.PNT.prefix_real_enclosure
    (fun p hp2 hpN => LogBounds.logLower_spec p hp2 (by omega)) n hn

#print axioms kernel_only_psi_08033
end RHFrontier.FinitePsiPV.KernelControl
