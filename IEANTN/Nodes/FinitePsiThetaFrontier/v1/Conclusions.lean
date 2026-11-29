/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Mathlib.NumberTheory.Chebyshev

/-! Complete first-block prime-power correction consuming the finite source-first
psi bound. Both old and new functions retain the seventh-root term and exact
lower-scale theta difference. No false all-real1.95 theta input is used. -/
namespace FinitePsiThetaFrontier.v1
open Real

noncomputable def root (x : ℝ) (k : ℕ) : ℝ := x ^ ((k : ℝ)⁻¹)
noncomputable def mass (c x : ℝ) : ℝ :=
  root x 2 + root x 3 - (81 / 100 : ℝ) * sqrt (root x 2) - c * sqrt (root x 3) +
    root x 7 - (94 / 100 : ℝ) * sqrt (root x 7) +
      (Chebyshev.theta (root x 5) - Chebyshev.theta (root x 6))
noncomputable def deviation (c x : ℝ) : ℝ := mass c x - (94 / 100 : ℝ) * sqrt x

/-- Actual prime-power mass after the finite numerical source update. -/
def power_correction : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  mass (8033 / 10000) x ≤ Chebyshev.psi x - Chebyshev.theta x

/-- Exact whole-function gain versus the already sharpened published .81 child route. -/
def exact_gain : Prop := ∀ x : ℝ, 0 ≤ x →
  mass (8033 / 10000) x - mass (81 / 100) x = (67 / 10000 : ℝ) * root x 6

/-- Actual directional theta consequence, for every point of the complete real interval. -/
def theta_deviation : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  deviation (8033 / 10000) x ≤ x - Chebyshev.theta x

/-- Strict comparison and actual theta bound retain the same complete first block. -/
def theta_strict : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  deviation (81 / 100) x < deviation (8033 / 10000) x ∧
    deviation (8033 / 10000) x ≤ x - Chebyshev.theta x

/-- Stronger actual signed Table1 row consumer on its exact finite slab. -/
def table20_theta : Prop := ∀ x : ℝ, 20000000000 ≤ x → x ≤ 40000000000 →
  -(75 / 100 : ℝ) * sqrt x + mass (8033 / 10000) x ≤ x - Chebyshev.theta x

end FinitePsiThetaFrontier.v1
