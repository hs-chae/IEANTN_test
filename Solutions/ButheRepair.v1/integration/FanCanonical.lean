/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FanPomeranceInputs.v1.Conclusions
import FanPhiIteration

/-! Exact identification of the original counting function and named source
inputs. No recurrence or endpoint statement is assumed by these adapters. -/
namespace ButheRepair.FanCanonical
open FanPomerance

theorem phi_eq (x y : ℝ) : RealCounts.Phi x y = IEANTN.roughPrimeCount x y := rfl

theorem base_input (source : FanPomeranceInputs.v1.base_c3) :
    RealCounts.OpenBound 3 baseCoefficient := source

theorem large_input (source : FanPomeranceInputs.v1.large_u) :
    Iteration.LargeUInput := source

theorem rough_241 (finitePsi : ButheNumerics.v1.eq_6_2)
    (globalPsi : Buthe.v1.theorem_2_psi) (largeInput : Abel.BKLNWCor11_2)
    (base : FanPomeranceInputs.v1.base_c3) (large : FanPomeranceInputs.v1.large_u)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) :
    (IEANTN.roughPrimeCount x y : ℝ) < (3/5 : ℝ)*x/Real.log y := by
  simpa only [phi_eq,finalCoefficient] using
    Iteration.original_iteration_conclusion finitePsi globalPsi largeInput
      (base_input base) (large_input large) hy h2

#print axioms phi_eq
#print axioms base_input
#print axioms large_input
#print axioms rough_241
end ButheRepair.FanCanonical
