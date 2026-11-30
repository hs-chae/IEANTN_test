/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev

/-! Counts of positive integers with no prime factor at most a real cutoff.
Source domains have x≥0,y≥0. Totalized negative floor values are not used by
the Fan--Pomerance input or repaired consumer. Definitions only. -/
namespace IEANTN

def RoughPositive (n p : ℕ) : Prop := 0 < n ∧ ∀ q, q.Prime → q ∣ n → p ≤ q

noncomputable def roughPrimeFinset (N p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => RoughPositive n p)

/-- Actual Phi(x,y), including1 and excluding every prime factor≤y. -/
noncomputable def roughPrimeCount (x y : ℝ) : ℕ :=
  (roughPrimeFinset ⌊x⌋₊ (⌊y⌋₊+1)).card

end IEANTN
