/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.BellottiWongZeroCount.v1.Conclusions
import IEANTN.Nodes.ZeroCountEnvelope.v1.Conclusions
import Mathlib

/-! Bellotti–Wong arXiv2412.15470v2, Corollary1.3, PDFp3.
All four logarithmic branches use the source's center without7/8. The derived
signed bounds use the actual closed multiplicity count with full7/8 center.
Weighted sums count exactly a<Imρ≤b, with multiplicity, for arbitrary C1 weights.
Published constants are explicit source claims; no RH is needed or added. -/
namespace BellottiWongZeroCount.v2
open Real Set

noncomputable def corFirst (L : ℝ) : ℝ :=
  (2471 / 20000 : ℝ) * L + min ((3391 / 50000 : ℝ) * log L + 156449 / 25000)
    ((97933 / 100000 : ℝ) * log L + 102927 / 50000)

noncomputable def corSecond (L : ℝ) : ℝ :=
  (4183 / 25000 : ℝ) * L + min ((8633 / 50000 : ℝ) * log L + 98167 / 50000)
    ((161679 / 100000 : ℝ) * log L + 140271 / 100000)

/-- Exact unconditional published Corollary1.3, both bounds and all four branches. -/
def corollary_1_3 : Prop := ∀ T : ℝ, exp 1 ≤ T →
  |ZeroCount.v1.zetaNClosed T - v1.mainWithoutConstant T| ≤ corFirst (log T) ∧
    |ZeroCount.v1.zetaNClosed T - v1.mainWithoutConstant T| ≤ corSecond (log T)

noncomputable def rosser (L : ℝ) : ℝ := (1 / 5 : ℝ) * L + 2

noncomputable def upper (L : ℝ) : ℝ :=
  min (rosser L) (min (ZeroCountEnvelope.v1.bwFirstAllowance L - 7 / 4)
    (min (ZeroCountEnvelope.v1.bwSecondAllowance L - 7 / 4)
      (min (corFirst L - 7 / 8) (corSecond L - 7 / 8))))

noncomputable def lower (L : ℝ) : ℝ :=
  min (rosser L) (min (ZeroCountEnvelope.v1.bwFirstAllowance L)
    (min (ZeroCountEnvelope.v1.bwSecondAllowance L)
      (min (corFirst L + 7 / 8) (corSecond L + 7 / 8))))

noncomputable def remainder (T : ℝ) : ℝ :=
  ZeroCount.v1.zetaNClosed T - ZeroCount.v1.rvmMain T

noncomputable def previousSignedUpper (L : ℝ) : ℝ :=
  min (rosser L) (min (ZeroCountEnvelope.v1.bptAllowance L)
    (min (ZeroCountEnvelope.v1.bwFirstAllowance L - 7 / 4)
      (ZeroCountEnvelope.v1.bwSecondAllowance L - 7 / 4)))

/-- Every real height on the complete published domain, with the correct signs. -/
def signed_envelope : Prop := ∀ T : ℝ, exp 1 ≤ T →
  -lower (log T) ≤ remainder T ∧ remainder T ≤ upper (log T)

/-- The source extension improves an already correctly centered old portfolio. -/
def corollary_strict_gain : Prop := ∀ L : ℝ, 20 ≤ L → L ≤ 25 →
  upper L + (1 / 4 : ℝ) < previousSignedUpper L

noncomputable def density (T : ℝ) : ℝ := log (T / (2 * Real.pi)) / (2 * Real.pi)

noncomputable def weightedBudget (U V : ℝ → ℝ) (φ d : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, φ t * density t) + φ b * U (log b) + φ a * V (log a) +
    ∫ t in a..b, max 0 (-d t) * U (log t) + max 0 (d t) * V (log t)

/-- Actual finite weighted zero sum; only endpoint weights need be nonnegative. -/
def weighted_zero : Prop := ∀ (a b : ℝ) (φ d : ℝ → ℝ), exp 1 ≤ a → a ≤ b →
  (∀ t ∈ uIcc a b, HasDerivAt φ (d t) t) → ContinuousOn d (uIcc a b) →
  0 ≤ φ a → 0 ≤ φ b →
  IEANTN.zetaZeroesSum Set.univ (Ioc a b) (fun ρ => φ ρ.im) ≤
    weightedBudget upper lower φ d a b

/-- Strict whole-budget gain against the same Rosser absolute-derivative expression. -/
def weighted_budget_gain : Prop := ∀ (a b : ℝ) (φ d : ℝ → ℝ),
  exp 1 ≤ a → a ≤ b → 20 ≤ log b → log b ≤ 25 →
  ContinuousOn d (uIcc a b) → 0 ≤ φ a → 0 < φ b →
  weightedBudget upper lower φ d a b + φ b / 4 < weightedBudget rosser rosser φ d a b

/-- Actual weighted-zero consumer of the source-conditional bound and strict gain. -/
def weighted_improves : Prop := ∀ (a b : ℝ) (φ d : ℝ → ℝ),
  exp 1 ≤ a → a ≤ b → 20 ≤ log b → log b ≤ 25 →
  (∀ t ∈ uIcc a b, HasDerivAt φ (d t) t) → ContinuousOn d (uIcc a b) →
  0 ≤ φ a → 0 < φ b →
  IEANTN.zetaZeroesSum Set.univ (Ioc a b) (fun ρ => φ ρ.im) ≤
      weightedBudget upper lower φ d a b ∧
    weightedBudget upper lower φ d a b + φ b / 4 < weightedBudget rosser rosser φ d a b

end BellottiWongZeroCount.v2
