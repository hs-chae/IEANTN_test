/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Vocabulary.RoughPrimeFactors

/-! Original Fan--Pomerance inputs, separate from the repaired five-step proof.
These are primary-source literature roots, not newly asserted Lean axioms. -/
namespace FanPomeranceInputs.v1

/-- Published JNT254(2024), pp179 and181, Section5, combined in equation19
onp181: c3=.57163 for all y≥241 and y²≤x<y³. The primary source is STRICT;
this is its explicitly sufficient nonstrict weakening. The right endpoint is
excluded and is recovered by a proved cutoff-limit adapter in the solution. -/
def base_c3 : Prop := ∀ x y : ℝ, 241 ≤ y → y^2 ≤ x → x < y^3 →
  (IEANTN.roughPrimeCount x y : ℝ) ≤ (57163/100000 : ℝ)*x/Real.log y

/-- Published pp174--179, Section4: the original Theorem1 conclusion for
u=log(x)/log(y)≥7.5 and y≥241. The last subcase's .5995 is not claimed
uniformly over the earlier subcases. -/
def large_u : Prop := ∀ x y : ℝ, 0 < x → 241 ≤ y →
  (15/2 : ℝ) ≤ Real.log x/Real.log y →
  (IEANTN.roughPrimeCount x y : ℝ) < (3/5 : ℝ)*x/Real.log y

end FanPomeranceInputs.v1
