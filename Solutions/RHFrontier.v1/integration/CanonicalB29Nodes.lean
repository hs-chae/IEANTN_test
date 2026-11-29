/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import CanonicalB29
namespace FinitePsiThetaKernel.v1

theorem challenge_punctured_08 : punctured_08 := RHFrontier.NetworkKernelTheta.punctured_08

theorem challenge_cube_child_08 (finite : punctured_08) : cube_child_08 :=
  RHFrontier.NetworkKernelTheta.cube_child_08 finite

theorem challenge_power_correction (cube : cube_child_08)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi) : power_correction :=
  RHFrontier.NetworkKernelTheta.power_correction cube band main

theorem challenge_exact_gain : exact_gain := RHFrontier.NetworkKernelTheta.exact_gain

theorem challenge_theta_deviation (mass : power_correction) (main : Buthe.v1.theorem_2_psi) :
    theta_deviation := RHFrontier.NetworkKernelTheta.theta_deviation mass main

theorem challenge_theta_strict (bound : theta_deviation) (gain : exact_gain) : theta_strict :=
  RHFrontier.NetworkKernelTheta.theta_strict bound gain

theorem challenge_table20_theta (mass : power_correction)
    (table : Buthe.v1.table_1_interval_bounds) : table20_theta :=
  RHFrontier.NetworkKernelTheta.table20_theta mass table
end FinitePsiThetaKernel.v1

namespace RHFrontier.NetworkKernelTheta
/-- The actual punctured numerical theorem, its cube-child domain argument
and the complete prime-power transfer are all consumed. This route is kernel
mathematics and is not source-first verification of the participant C code. -/
theorem actual_kernel_theta_strict (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) : FinitePsiThetaKernel.v1.theta_strict :=
  FinitePsiThetaKernel.v1.challenge_theta_strict
    (FinitePsiThetaKernel.v1.challenge_theta_deviation
      (FinitePsiThetaKernel.v1.challenge_power_correction
        (FinitePsiThetaKernel.v1.challenge_cube_child_08
          FinitePsiThetaKernel.v1.challenge_punctured_08) band main) main)
    FinitePsiThetaKernel.v1.challenge_exact_gain
end RHFrontier.NetworkKernelTheta

#print axioms FinitePsiThetaKernel.v1.challenge_punctured_08
#print axioms FinitePsiThetaKernel.v1.challenge_cube_child_08
#print axioms FinitePsiThetaKernel.v1.challenge_power_correction
#print axioms FinitePsiThetaKernel.v1.challenge_exact_gain
#print axioms FinitePsiThetaKernel.v1.challenge_theta_deviation
#print axioms FinitePsiThetaKernel.v1.challenge_theta_strict
#print axioms FinitePsiThetaKernel.v1.challenge_table20_theta
#print axioms RHFrontier.NetworkKernelTheta.actual_kernel_theta_strict
