/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FinitePsiThetaFrontier.v1.Conclusions

/-! One proved complete first-block transfer schema for every finite psi
provider. A new source program must prove the explicit finite-band predicate;
no proposed numerical coefficient is asserted by this generic node. -/
namespace FinitePsiThetaTransfer.v1
open Real

def FiniteBand (γ : ℝ) : Prop := ∀ t : ℝ, 101 ≤ t → t ≤ 12000 →
  |Chebyshev.psi t - t| ≤ γ * sqrt t

/-- Generic actual prime-power correction; the numerical provider is an explicit argument. -/
def correction_schema : Prop := ∀ γ : ℝ, FiniteBand γ →
  ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
    FinitePsiThetaFrontier.v1.mass γ x ≤ Chebyshev.psi x - Chebyshev.theta x

/-- Reuse the same analytic proof for any verified finite coefficient. -/
def theta_schema : Prop := ∀ γ : ℝ, FiniteBand γ →
  ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
    FinitePsiThetaFrontier.v1.deviation γ x ≤ x - Chebyshev.theta x

/-- Actual signed Table1 row20, with the same finite coefficient parameter. -/
def table20_schema : Prop := ∀ γ : ℝ, FiniteBand γ →
  ∀ x : ℝ, 20000000000 ≤ x → x ≤ 40000000000 →
    -(75 / 100 : ℝ) * sqrt x + FinitePsiThetaFrontier.v1.mass γ x ≤ x - Chebyshev.theta x

/-- The exact update gain keeps every old first-block term. -/
def exact_update : Prop := ∀ γold γnew x : ℝ, 0 ≤ x →
  FinitePsiThetaFrontier.v1.mass γnew x - FinitePsiThetaFrontier.v1.mass γold x =
    (γold - γnew) * FinitePsiThetaFrontier.v1.root x 6

/-- Any improved verified provider gives a strictly improved actual theta bound. -/
def strict_update_schema : Prop := ∀ γold γnew : ℝ, γnew < γold → FiniteBand γnew →
  ∀ x : ℝ, (10 : ℝ)^10 ≤ x → x ≤ (12000 : ℝ)^3 →
    FinitePsiThetaFrontier.v1.deviation γold x < FinitePsiThetaFrontier.v1.deviation γnew x ∧
      FinitePsiThetaFrontier.v1.deviation γnew x ≤ x - Chebyshev.theta x

/-- The actual existing source-first .8033 output instantiates the schema.
This is an alternative proof of the unchanged existing literal conclusion. -/
def current_theta : Prop := FinitePsiThetaFrontier.v1.theta_deviation

end FinitePsiThetaTransfer.v1
