/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FinitePsiThetaFrontier.v1.Conclusions

/-! Complete first-block transfer of a restricted source-state postcondition.
The cube children lie in[2000,12000]. All seventh-root and exact theta-difference
terms are retained, with the original external psi/Table1 contracts explicit. -/
namespace FinitePsiThetaFrontier.v3
open Real FinitePsiThetaFrontier.v1

def power_correction : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  mass (712121 / 1000000) x ≤ Chebyshev.psi x - Chebyshev.theta x

def theta_deviation : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  deviation (712121 / 1000000) x ≤ x - Chebyshev.theta x

def theta_strict : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  deviation (81 / 100) x < deviation (712121 / 1000000) x ∧
    deviation (712121 / 1000000) x ≤ x - Chebyshev.theta x

def table20_theta : Prop := ∀ x : ℝ, 20000000000 ≤ x → x ≤ 40000000000 →
  -(75 / 100 : ℝ) * sqrt x + mass (712121 / 1000000) x ≤ x - Chebyshev.theta x

def exact_gain : Prop := ∀ x : ℝ, 0 ≤ x →
  mass (712121 / 1000000) x - mass (81 / 100) x =
    (97879 / 1000000 : ℝ) * root x 6

def exact_previous_source_gain : Prop := ∀ x : ℝ, 0 ≤ x →
  mass (712121 / 1000000) x - mass (8032351 / 10000000) x =
    (911141 / 10000000 : ℝ) * root x 6

def exact_kernel_child_gain : Prop := ∀ x : ℝ, 0 ≤ x →
  mass (712121 / 1000000) x - mass (4 / 5) x =
    (87879 / 1000000 : ℝ) * root x 6

def strict_source_update : Prop := ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
  deviation (8032351 / 10000000) x < deviation (712121 / 1000000) x ∧
    deviation (712121 / 1000000) x ≤ x - Chebyshev.theta x

end FinitePsiThetaFrontier.v3
