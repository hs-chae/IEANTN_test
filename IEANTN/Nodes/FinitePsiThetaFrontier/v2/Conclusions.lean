/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FinitePsiThetaFrontier.v1.Conclusions

/-! New source-first finite coefficient, unchanged complete prime-power block.
The generic transfer proof is reused. This is a derived conditional theorem,
not a claim that a strongest published theta envelope has been established. -/
namespace FinitePsiThetaFrontier.v2
open Real FinitePsiThetaFrontier.v1

def power_correction : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  mass (8032351 / 10000000) x ≤ Chebyshev.psi x - Chebyshev.theta x

def exact_gain : Prop := ∀ x : ℝ, 0 ≤ x →
  mass (8032351 / 10000000) x - mass (81 / 100) x =
    (67649 / 10000000 : ℝ) * root x 6

def theta_deviation : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  deviation (8032351 / 10000000) x ≤ x - Chebyshev.theta x

def theta_strict : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  deviation (81 / 100) x < deviation (8032351 / 10000000) x ∧
    deviation (8032351 / 10000000) x ≤ x - Chebyshev.theta x

def table20_theta : Prop := ∀ x : ℝ, 20000000000 ≤ x → x ≤ 40000000000 →
  -(75 / 100 : ℝ) * sqrt x + mass (8032351 / 10000000) x ≤ x - Chebyshev.theta x

def exact_previous_source_gain : Prop := ∀ x : ℝ, 0 ≤ x →
  mass (8032351 / 10000000) x - mass (8033 / 10000) x =
    (649 / 10000000 : ℝ) * root x 6

end FinitePsiThetaFrontier.v2
