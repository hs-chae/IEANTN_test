/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FinitePsiThetaFrontier.v1.Conclusions

/-! Kernel-only finite numerical provider and its actual cube-child transfer.
The .8 predicate has an explicit floor1422 puncture. It is not a global finite
.8 band, and ordinary kernel evaluation is not source-first PV. -/
namespace FinitePsiThetaKernel.v1
open Real FinitePsiThetaFrontier.v1

def punctured_08 : Prop := ∀ t : ℝ, 17 ≤ t → t < 16384 → ⌊t⌋₊ ≠ 1422 →
  |Chebyshev.psi t - t| ≤ (4 / 5 : ℝ) * sqrt t

def cube_child_08 : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  root x 3 - (4 / 5 : ℝ) * sqrt (root x 3) ≤ Chebyshev.psi (root x 3)

def power_correction : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  mass (4 / 5) x ≤ Chebyshev.psi x - Chebyshev.theta x

def exact_gain : Prop := ∀ x : ℝ, 0 ≤ x →
  mass (4 / 5) x - mass (81 / 100) x = (1 / 100 : ℝ) * root x 6

def theta_deviation : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  deviation (4 / 5) x ≤ x - Chebyshev.theta x

def theta_strict : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  deviation (81 / 100) x < deviation (4 / 5) x ∧
    deviation (4 / 5) x ≤ x - Chebyshev.theta x

def table20_theta : Prop := ∀ x : ℝ, 20000000000 ≤ x → x ≤ 40000000000 →
  -(75 / 100 : ℝ) * sqrt x + mass (4 / 5) x ≤ x - Chebyshev.theta x

end FinitePsiThetaKernel.v1
