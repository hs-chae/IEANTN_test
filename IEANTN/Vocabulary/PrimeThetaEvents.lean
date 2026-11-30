/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev

/-! Integer prime-event notation. This module contains definitions only. -/
namespace IEANTN

/-- The strict left prefix at an integer event `q`: the sum of `log p` for primes `p < q`.
The endpoint is excluded even when `q` is itself prime. The equivalence with the
real-function left limit and with `theta(q) - log(q)` for prime `q` is proved in
the Büthe repair solution, not assumed in this definition. -/
noncomputable def primeThetaLeft (q : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE q).erase q, Real.log p

end IEANTN
