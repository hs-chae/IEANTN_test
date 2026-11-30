/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FanPsiOnly
import FanCanonical
import IEANTN.Nodes.BKLNW.v5.Conclusions

/-! Exact canonical adapters. A proved uniform epsilon conclusion is consumed
by the actual real-counting argument. The closed four-original-root application
has no finite-psi, Table1, or false theta premise. -/
namespace ButheRepair.FanPsiOnlyCanonical
open FanPomerance

theorem uniform_budget (globalPsi : Buthe.v1.theorem_2_psi)
    (largeInput : BKLNW.v5.corollary_11_2_k2) :
    ∀ q r : ℕ, q.Prime → r.Prime → 241 ≤ q → q ≤ r → r^3 ≤ q^4 →
      (-1/Real.log q+1/Real.log r+
        ∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), 1/((p : ℝ)*Real.log p))*Real.log q ≤
          (1/103 : ℝ) := by
  exact PsiOnlyFinal.uniform_budget globalPsi largeInput

theorem rough_from_budget
    (budget : ∀ q r : ℕ, q.Prime → r.Prime → 241 ≤ q → q ≤ r → r^3 ≤ q^4 →
      (-1/Real.log q+1/Real.log r+
        ∑ p ∈ (Nat.primesLE r).filter (q ≤ ·), 1/((p : ℝ)*Real.log p))*Real.log q ≤
          (1/103 : ℝ))
    (base : FanPomeranceInputs.v1.base_c3) (large : FanPomeranceInputs.v1.large_u)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) :
    (IEANTN.roughPrimeCount x y : ℝ) < (3/5 : ℝ)*x/Real.log y := by
  simpa only [FanCanonical.phi_eq, finalCoefficient] using
    IterationBudget.original_iteration_conclusion budget
      (FanCanonical.base_input base) (FanCanonical.large_input large) hy h2

theorem rough_241 (globalPsi : Buthe.v1.theorem_2_psi)
    (largeInput : BKLNW.v5.corollary_11_2_k2)
    (base : FanPomeranceInputs.v1.base_c3) (large : FanPomeranceInputs.v1.large_u)
    {x y : ℝ} (hy : 241 ≤ y) (h2 : y^2 ≤ x) :
    (IEANTN.roughPrimeCount x y : ℝ) < (3/5 : ℝ)*x/Real.log y :=
  rough_from_budget (uniform_budget globalPsi largeInput) base large hy h2

end ButheRepair.FanPsiOnlyCanonical
