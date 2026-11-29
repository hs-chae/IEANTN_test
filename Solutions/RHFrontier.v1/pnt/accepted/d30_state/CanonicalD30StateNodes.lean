/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CanonicalD30State

theorem FinitePsiSource.v3.challenge_psi_0712121 : FinitePsiSource.v3.psi_0712121 :=
  RHFrontier.NetworkD30State.psi_0712121
theorem FinitePsiThetaFrontier.v3.challenge_power_correction
    (finitepsisource_v3_psi_0712121 : FinitePsiSource.v3.psi_0712121)
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaFrontier.v3.power_correction :=
  RHFrontier.NetworkD30State.power_correction finitepsisource_v3_psi_0712121 buthenumerics_v1_eq_6_2 buthe_v1_theorem_2_psi

theorem FinitePsiThetaFrontier.v3.challenge_theta_deviation
    (finitepsisource_v3_psi_0712121 : FinitePsiSource.v3.psi_0712121)
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaFrontier.v3.theta_deviation :=
  RHFrontier.NetworkD30State.theta_deviation finitepsisource_v3_psi_0712121 buthenumerics_v1_eq_6_2 buthe_v1_theorem_2_psi

theorem FinitePsiThetaFrontier.v3.challenge_theta_strict
    (finitepsisource_v3_psi_0712121 : FinitePsiSource.v3.psi_0712121)
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaFrontier.v3.theta_strict :=
  RHFrontier.NetworkD30State.theta_strict finitepsisource_v3_psi_0712121 buthenumerics_v1_eq_6_2 buthe_v1_theorem_2_psi

theorem FinitePsiThetaFrontier.v3.challenge_table20_theta
    (finitepsisource_v3_psi_0712121 : FinitePsiSource.v3.psi_0712121)
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi)
    (buthe_v1_table_1_interval_bounds : Buthe.v1.table_1_interval_bounds) :
    FinitePsiThetaFrontier.v3.table20_theta :=
  RHFrontier.NetworkD30State.table20_theta finitepsisource_v3_psi_0712121 buthenumerics_v1_eq_6_2 buthe_v1_theorem_2_psi buthe_v1_table_1_interval_bounds

theorem FinitePsiThetaFrontier.v3.challenge_exact_gain : FinitePsiThetaFrontier.v3.exact_gain :=
  RHFrontier.NetworkD30State.exact_gain

theorem FinitePsiThetaFrontier.v3.challenge_exact_previous_source_gain : FinitePsiThetaFrontier.v3.exact_previous_source_gain :=
  RHFrontier.NetworkD30State.exact_previous_source_gain

theorem FinitePsiThetaFrontier.v3.challenge_exact_kernel_child_gain : FinitePsiThetaFrontier.v3.exact_kernel_child_gain :=
  RHFrontier.NetworkD30State.exact_kernel_child_gain

theorem FinitePsiThetaFrontier.v3.challenge_strict_source_update
    (finitepsisource_v3_psi_0712121 : FinitePsiSource.v3.psi_0712121)
    (buthenumerics_v1_eq_6_2 : ButheNumerics.v1.eq_6_2)
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaFrontier.v3.strict_source_update :=
  RHFrontier.NetworkD30State.strict_source_update finitepsisource_v3_psi_0712121 buthenumerics_v1_eq_6_2 buthe_v1_theorem_2_psi

#print axioms FinitePsiSource.v3.challenge_psi_0712121
#print axioms FinitePsiThetaFrontier.v3.challenge_power_correction
#print axioms FinitePsiThetaFrontier.v3.challenge_theta_deviation
#print axioms FinitePsiThetaFrontier.v3.challenge_theta_strict
#print axioms FinitePsiThetaFrontier.v3.challenge_table20_theta
#print axioms FinitePsiThetaFrontier.v3.challenge_exact_gain
#print axioms FinitePsiThetaFrontier.v3.challenge_exact_previous_source_gain
#print axioms FinitePsiThetaFrontier.v3.challenge_exact_kernel_child_gain
#print axioms FinitePsiThetaFrontier.v3.challenge_strict_source_update

namespace RHFrontier.NetworkD30State

/-- The canonical program-provider node is actually instantiated in the final
strict theta consumer; only the original published analytic premises remain. -/
theorem actual_source_theta_strict (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) : FinitePsiThetaFrontier.v3.theta_strict :=
  FinitePsiThetaFrontier.v3.challenge_theta_strict
    FinitePsiSource.v3.challenge_psi_0712121 band main

theorem actual_source_update (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) : FinitePsiThetaFrontier.v3.strict_source_update :=
  FinitePsiThetaFrontier.v3.challenge_strict_source_update
    FinitePsiSource.v3.challenge_psi_0712121 band main

theorem actual_table20 (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) (table : Buthe.v1.table_1_interval_bounds) :
    FinitePsiThetaFrontier.v3.table20_theta :=
  FinitePsiThetaFrontier.v3.challenge_table20_theta
    FinitePsiSource.v3.challenge_psi_0712121 band main table

#print axioms actual_source_theta_strict
#print axioms actual_source_update
#print axioms actual_table20

open Lean in
run_cmd do
  let env ← getEnv
  for (root, consumer) in #[
      (``actual_source_theta_strict, `FinitePsiThetaFrontier.v3.challenge_theta_strict),
      (``actual_source_update, `FinitePsiThetaFrontier.v3.challenge_strict_source_update),
      (``actual_table20, `FinitePsiThetaFrontier.v3.challenge_table20_theta)] do
    let some (.thmInfo info) := env.find? root | throwError "Missing actual canonical consumer {root}"
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError "Unaccepted actual canonical axiom {root}: {axioms}"
    unless info.value.getUsedConstants.contains consumer &&
        info.value.getUsedConstants.contains `FinitePsiSource.v3.challenge_psi_0712121 do
      throwError "Canonical source output/consumer not both used {root}"
  logInfo "D30_ACTUAL_CANONICAL_SOURCE_OUTPUT_CONSUMED_PASS roots3 edges6"
end RHFrontier.NetworkD30State
