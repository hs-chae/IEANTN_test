/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FinitePsiEndpointSource
import FinitePsiEndpointNumerics
import FinitePsiBudgets
import FinitePsiPrefixBounds
import FinitePsiEndpointCells
import FiniteLogBounds
import ScalarHost
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RHFrontier.FinitePsiEndpointPV
open GoldbachDirect RH080Next.ScalarHost
open RHFrontier.FinitePsiPV

/-- Arithmetic projection of this fixed source's complete streamed check.
This is a fixed-input refinement; it is not a claim about arbitrary grid sizes. -/
def arithmeticResult : Nat := if CheckModel.checkLoop 11999 2 (0, 0) then 0 else 1

theorem fixed_source_model_refinement :
    Execution.call 30000 "psi_check_endpoint_cells" [] = some arithmeticResult := by
  simpa only [arithmeticResult, CheckModel.all_endpoint_cells_checked, ↓reduceIte]
    using actual_endpoint_check

def SourceMainResult (out : Nat) : Prop :=
  Correspondence.SourceSyntaxCorresponds source program ∧
    mainOutput program (fun f => Execution.call 30000 f []) = some [out]

theorem actual_main_shape (run : String → Option Nat) :
    mainOutput program run = callSequence run ["psi_check_endpoint_cells"] := rfl

theorem actual_main_model_output :
    mainOutput program (fun f => Execution.call 30000 f []) = some [arithmeticResult] := by
  rw [actual_main_shape]
  simp only [callSequence, fixed_source_model_refinement, Option.bind_some]
  rfl

theorem actual_source_main_result : SourceMainResult 0 := by
  refine ⟨actual_source_syntax, ?_⟩
  simpa only [arithmeticResult, CheckModel.all_endpoint_cells_checked, ↓reduceIte]
    using actual_main_model_output

/-- An accepted actual status word supplies the success of the same source
algorithm's arithmetic projection; all finite cell checks are then recovered
by the general streamed-loop theorem. -/
theorem source_output_check (actual : SourceMainResult 0) :
    CheckModel.checkLoop 11999 2 (0, 0) = true := by
  have returned : arithmeticResult = 0 := by
    simpa using actual_main_model_output.symm.trans actual.2
  by_contra failed
  simp [arithmeticResult, failed] at returned

theorem source_output_budgets (actual : SourceMainResult 0)
    (n : Nat) (hn : 101 ≤ n) (hN : n ≤ 12000) :
    CheckModel.upper n ≤ 1000000000 * n + 1000000 * CheckModel.leftMilli n ∧
      1000000000 * (n + 1) ≤ CheckModel.lower n + 1000000 * CheckModel.rightMilli n ∧
      (10 * CheckModel.leftMilli n)^2 ≤ 8033^2 * n ∧
      (10 * CheckModel.rightMilli n)^2 ≤ 8033^2 * (n + 1) := by
  apply CheckModel.cell_true_budget n hn
  exact CheckModel.checkLoop_true_prefix 11999 2 (by omega) (source_output_check actual)
    n (by omega) (by omega)

theorem source_output_psi_08033 (actual : SourceMainResult 0)
    {x : ℝ} (hx : 101 ≤ x) (hX : x ≤ 12000) :
    |Chebyshev.psi x - x| ≤ (8033 / 10000 : ℝ) * Real.sqrt x := by
  apply RHFrontier.PNT.psi_08033_from_milli_endpoints (A := 101) (B := 12000)
    CheckModel.lower CheckModel.upper CheckModel.leftMilli CheckModel.rightMilli
    ?_ (source_output_budgets actual) hx hX
  intro n _ hn
  exact RHFrontier.PNT.prefix_real_enclosure
    (fun p hp2 hpN => LogBounds.logLower_spec p hp2 (by omega)) n hn

/-- Complete finite source-first provider: actual C characters, actual main,
checked unsigned execution, quantitative log/prime-power mathematics, and every
real point of the closed interval are connected with no numerical premise. -/
theorem source_first_psi_08033 {x : ℝ} (hx : 101 ≤ x) (hX : x ≤ 12000) :
    |Chebyshev.psi x - x| ≤ (8033 / 10000 : ℝ) * Real.sqrt x := by
  exact source_output_psi_08033 actual_source_main_result hx hX

#print axioms fixed_source_model_refinement
#print axioms actual_source_main_result
#print axioms source_output_check
#print axioms source_output_psi_08033
#print axioms source_first_psi_08033
end RHFrontier.FinitePsiEndpointPV
