/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import CanonicalFinitePsiTheta
namespace FinitePsiThetaFrontier.v1

theorem challenge_power_correction
    (finite : FinitePsiSource.v1.psi_08033) (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) : power_correction :=
  RHFrontier.NetworkFinitePsiTheta.power_correction finite band main

theorem challenge_exact_gain : exact_gain := RHFrontier.NetworkFinitePsiTheta.exact_gain

theorem challenge_theta_deviation (mass : power_correction) (main : Buthe.v1.theorem_2_psi) :
    theta_deviation := RHFrontier.NetworkFinitePsiTheta.theta_deviation mass main

theorem challenge_theta_strict (bound : theta_deviation) (gain : exact_gain) : theta_strict :=
  RHFrontier.NetworkFinitePsiTheta.theta_strict bound gain

theorem challenge_table20_theta (mass : power_correction)
    (table : Buthe.v1.table_1_interval_bounds) : table20_theta :=
  RHFrontier.NetworkFinitePsiTheta.table20_theta mass table
end FinitePsiThetaFrontier.v1

#print axioms FinitePsiThetaFrontier.v1.challenge_power_correction
#print axioms FinitePsiThetaFrontier.v1.challenge_exact_gain
#print axioms FinitePsiThetaFrontier.v1.challenge_theta_deviation
#print axioms FinitePsiThetaFrontier.v1.challenge_theta_strict
#print axioms FinitePsiThetaFrontier.v1.challenge_table20_theta
