/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import ButheThetaSourceAPI
import ButheLeeBridge
import IEANTN.Nodes.Buthe.v1.Conclusions

/-! The actual C-derived finite input is consumed by the Lee--Nosal bridge.
The only remaining numerical input is the separate published global psi band.
This proves the finite bridge, not the RH analytic tail beyond 10^19. -/
namespace ButheRepair.LeeActual
open Real

theorem finite_input_from_source : ButheRepair.Lee.FiniteLeeInput := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hX
    exact ButheRepair.ThetaPV.SourceAPI.theta_abs_179 hx hX
  · intro x hx hX
    simpa only [show (182 / 100 : ℝ) = 91 / 50 by norm_num] using
      ButheRepair.ThetaPV.SourceAPI.theta_abs_182 hx hX
  · intro x hx hX
    simpa only [show (190 / 100 : ℝ) = 19 / 10 by norm_num] using
      ButheRepair.ThetaPV.SourceAPI.theta_abs_190 hx hX
  · intro x hx hX
    simpa only [show (195 / 100 : ℝ) = 39 / 20 by norm_num] using
      ButheRepair.ThetaPV.SourceAPI.theta_abs_195_from3400 hx hX

theorem finite_theta_bridge (global : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : 2657 ≤ x) (hX : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    |Chebyshev.theta x - x| ≤
      sqrt x * log x * (log x - log (log x)) / (8 * Real.pi) := by
  have psi : ButheRepair.Analytic.GlobalPsiBand := by
    intro y hy hY
    simpa only [show (0.94 : ℝ) = 47 / 50 by norm_num] using global y hy hY
  exact ButheRepair.Lee.finite_bridge finite_input_from_source psi hx hX

theorem source_and_finite_theta_bridge (global : Buthe.v1.theorem_2_psi)
    {x : ℝ} (hx : 2657 ≤ x) (hX : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    ButheRepair.ThetaPV.Consumer.SourceAccepted ∧
      |Chebyshev.theta x - x| ≤
        sqrt x * log x * (log x - log (log x)) / (8 * Real.pi) :=
  ⟨ButheRepair.ThetaPV.SourceAPI.actual_output.1, finite_theta_bridge global hx hX⟩

#print axioms finite_input_from_source
#print axioms finite_theta_bridge
#print axioms source_and_finite_theta_bridge

end ButheRepair.LeeActual
