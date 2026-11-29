/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import CanonicalD30
import CanonicalParametricThetaNodes

theorem FinitePsiSource.v2.challenge_psi_08032351 : FinitePsiSource.v2.psi_08032351 :=
  RHFrontier.NetworkD30.psi_08032351

namespace FinitePsiThetaFrontier.v2

theorem challenge_power_correction (transfer : FinitePsiThetaTransfer.v1.correction_schema)
    (finite : FinitePsiSource.v2.psi_08032351) : power_correction :=
  RHFrontier.NetworkD30.power_correction transfer finite

theorem challenge_exact_gain (gain : FinitePsiThetaTransfer.v1.exact_update) : exact_gain :=
  RHFrontier.NetworkD30.exact_gain gain

theorem challenge_theta_deviation (transfer : FinitePsiThetaTransfer.v1.theta_schema)
    (finite : FinitePsiSource.v2.psi_08032351) : theta_deviation :=
  RHFrontier.NetworkD30.theta_deviation transfer finite

theorem challenge_theta_strict (transfer : FinitePsiThetaTransfer.v1.strict_update_schema)
    (finite : FinitePsiSource.v2.psi_08032351) : theta_strict :=
  RHFrontier.NetworkD30.theta_strict transfer finite

theorem challenge_table20_theta (transfer : FinitePsiThetaTransfer.v1.table20_schema)
    (finite : FinitePsiSource.v2.psi_08032351) : table20_theta :=
  RHFrontier.NetworkD30.table20_theta transfer finite

theorem challenge_exact_previous_source_gain (gain : FinitePsiThetaTransfer.v1.exact_update) : exact_previous_source_gain :=
  RHFrontier.NetworkD30.exact_previous_source_gain gain
end FinitePsiThetaFrontier.v2

namespace RHFrontier.NetworkD30

/-- Both original published finite-psi inputs and the new actual C output are
consumed through the generic network schema; the analytic proof is reused. -/
theorem actual_source_theta_strict (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) : FinitePsiThetaFrontier.v2.theta_strict :=
  FinitePsiThetaFrontier.v2.challenge_theta_strict
    (FinitePsiThetaTransfer.v1.challenge_strict_update_schema
      (FinitePsiThetaTransfer.v1.challenge_theta_schema
        (FinitePsiThetaTransfer.v1.challenge_correction_schema band main) main)
      FinitePsiThetaTransfer.v1.challenge_exact_update)
    FinitePsiSource.v2.challenge_psi_08032351
end RHFrontier.NetworkD30

#print axioms FinitePsiSource.v2.challenge_psi_08032351
#print axioms FinitePsiThetaFrontier.v2.challenge_power_correction
#print axioms FinitePsiThetaFrontier.v2.challenge_exact_gain
#print axioms FinitePsiThetaFrontier.v2.challenge_theta_deviation
#print axioms FinitePsiThetaFrontier.v2.challenge_theta_strict
#print axioms FinitePsiThetaFrontier.v2.challenge_table20_theta
#print axioms FinitePsiThetaFrontier.v2.challenge_exact_previous_source_gain
#print axioms RHFrontier.NetworkD30.actual_source_theta_strict
