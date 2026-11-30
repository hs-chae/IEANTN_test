/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev

namespace BKLNW.v5
/-- BKLNW arXiv2002.11068v2, PDF p16, Corollary11.2, equation(3.39),
row k=2,M=3.965,X0=2. This is the original input cited by Fan--Pomerance,
JNT254(2024), p183. It is a literature claim, not a source-first re-verification. -/
def corollary_11_2_k2 : Prop := ∀ x : ℝ, 2 ≤ x →
  |Chebyshev.theta x-x| < (793/200 : ℝ)*x/Real.log x^2

end BKLNW.v5
