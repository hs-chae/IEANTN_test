/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiCheckSound
import FinitePsiCheckedCells
set_option autoImplicit false
namespace RHFrontier.FinitePsiPV.CheckModel

theorem all_checked_budgets (n : Nat) (hn : 101 ≤ n) (hN : n ≤ 12000) :
    upper n ≤ 1000000000 * n + 1000000 * leftMilli n ∧
      1000000000 * (n + 1) ≤ lower n + 1000000 * rightMilli n ∧
      (10 * leftMilli n)^2 ≤ 8033^2 * n ∧
      (10 * rightMilli n)^2 ≤ 8033^2 * (n + 1) := by
  apply cell_true_budget n hn
  exact checkLoop_true_prefix 11999 2 (by omega) all_endpoint_cells_checked n
    (by omega) (by omega)

#print axioms all_checked_budgets
end RHFrontier.FinitePsiPV.CheckModel
