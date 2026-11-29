/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import IEANTN.Nodes.BellottiWongZeroCount.v1.Conclusions
set_option autoImplicit false
noncomputable section
namespace RHFrontier.Exposure.SourcePredicates
open Real

/-- BPT2022 Corollary1, printedp743/PDFp4: only the common off-ordinate
statement is supplied as an input. No endpoint/right-limit extension is assumed. -/
def bptOffOrdinate : Prop := ∀ T : ℝ, 2 * π < T →
  (∀ z : ℂ, riemannZeta z = 0 → 0 < z.im → z.im ≠ T) →
    |ZeroCount.v1.zetaNClosed T - ZeroCount.v1.rvmMain T| ≤ (7 / 25) * log T

/-- Bellotti--Wong2412.15470v2 Corollary1.3, PDFp3, first pair of branches.
The source center has no7/8 and its common domain is T≥exp1. -/
def corFirst (L : ℝ) : ℝ :=
  (2471 / 20000 : ℝ) * L + min ((3391 / 50000 : ℝ) * log L + 156449 / 25000)
    ((97933 / 100000 : ℝ) * log L + 102927 / 50000)

/-- Same primary Corollary1.3, second pair; all four loglog branches retained. -/
def corSecond (L : ℝ) : ℝ :=
  (4183 / 25000 : ℝ) * L + min ((8633 / 50000 : ℝ) * log L + 98167 / 50000)
    ((161679 / 100000 : ℝ) * log L + 140271 / 100000)

def SourceCorollary13 : Prop := ∀ T : ℝ, exp 1 ≤ T →
  |ZeroCount.v1.zetaNClosed T - BellottiWongZeroCount.v1.mainWithoutConstant T| ≤
      corFirst (log T) ∧
    |ZeroCount.v1.zetaNClosed T - BellottiWongZeroCount.v1.mainWithoutConstant T| ≤
      corSecond (log T)

end RHFrontier.Exposure.SourcePredicates
