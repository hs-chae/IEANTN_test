/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FinitePsiSource.v3.Conclusions
import IEANTN.Nodes.FinitePsiThetaFrontier.v3.Conclusions
import D30StateTheta

namespace RHFrontier.NetworkD30State
open Real PNT.FinitePsiTheta

theorem psi_0712121 : FinitePsiSource.v3.psi_0712121 := by
  intro x hx hX
  exact RHFrontier.D30.SourceState.psi_0712121 hx hX

private theorem cube_of_source (finite : FinitePsiSource.v3.psi_0712121) :
    Punctured.CubeLowerBand (712121 / 1000000) := by
  intro x hx hX
  obtain ⟨low, high, _⟩ := Punctured.child_range hx hX
  have lower := (abs_le.mp (finite (root x 3) low (by linarith only [high]))).1
  linarith only [lower]

theorem power_correction (finite : FinitePsiSource.v3.psi_0712121)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaFrontier.v3.power_correction := by
  intro x hx hX
  change Complete.fullMass (712121 / 1000000) x ≤ Chebyshev.psi x - Chebyshev.theta x
  exact Punctured.correction (cube_of_source finite) band main hx hX

theorem theta_deviation (finite : FinitePsiSource.v3.psi_0712121)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaFrontier.v3.theta_deviation := by
  intro x hx hX
  change Complete.fullDeviation (712121 / 1000000) x ≤ x - Chebyshev.theta x
  exact Punctured.theta_bound (cube_of_source finite) band main hx hX

theorem theta_strict (finite : FinitePsiSource.v3.psi_0712121)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaFrontier.v3.theta_strict := by
  intro x hx hX
  change Complete.fullDeviation (81 / 100) x < Complete.fullDeviation (712121 / 1000000) x ∧
    Complete.fullDeviation (712121 / 1000000) x ≤ x - Chebyshev.theta x
  exact Punctured.strict_published_theta (by norm_num) (cube_of_source finite) band main hx hX

theorem table20_theta (finite : FinitePsiSource.v3.psi_0712121)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi)
    (table : Buthe.v1.table_1_interval_bounds) : FinitePsiThetaFrontier.v3.table20_theta := by
  intro x hx hX
  change -(75 / 100 : ℝ) * sqrt x + Complete.fullMass (712121 / 1000000) x ≤
    x - Chebyshev.theta x
  exact Punctured.table20_bound (cube_of_source finite) band main table hx hX

theorem exact_gain : FinitePsiThetaFrontier.v3.exact_gain := by
  intro x hx
  change Complete.fullMass (712121 / 1000000) x - Complete.fullMass (81 / 100) x =
    (97879 / 1000000 : ℝ) * root x 6
  exact SourceState.exact_published_gain hx

theorem exact_previous_source_gain : FinitePsiThetaFrontier.v3.exact_previous_source_gain := by
  intro x hx
  change Complete.fullMass (712121 / 1000000) x - Complete.fullMass (8032351 / 10000000) x =
    (911141 / 10000000 : ℝ) * root x 6
  exact SourceState.exact_source_update_gain hx

theorem exact_kernel_child_gain : FinitePsiThetaFrontier.v3.exact_kernel_child_gain := by
  intro x hx
  change Complete.fullMass (712121 / 1000000) x - Complete.fullMass (4 / 5) x =
    (87879 / 1000000 : ℝ) * root x 6
  exact SourceState.exact_kernel_update_gain hx

theorem strict_source_update (finite : FinitePsiSource.v3.psi_0712121)
    (band : ButheNumerics.v1.eq_6_2) (main : Buthe.v1.theorem_2_psi) :
    FinitePsiThetaFrontier.v3.strict_source_update := by
  intro x hx hX
  change Complete.fullDeviation (8032351 / 10000000) x <
      Complete.fullDeviation (712121 / 1000000) x ∧
    Complete.fullDeviation (712121 / 1000000) x ≤ x - Chebyshev.theta x
  exact Punctured.strict_update_theta (by norm_num) (cube_of_source finite) band main hx hX

#print axioms psi_0712121
#print axioms power_correction
#print axioms theta_deviation
#print axioms theta_strict
#print axioms table20_theta
#print axioms exact_gain
#print axioms exact_previous_source_gain
#print axioms exact_kernel_child_gain
#print axioms strict_source_update

open Lean in
private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString, body.hasLooseBVar 0) :: leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``psi_0712121, ``power_correction, ``theta_deviation, ``theta_strict,
    ``table20_theta, ``exact_gain, ``exact_previous_source_gain,
    ``exact_kernel_child_gain, ``strict_source_update]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected restricted canonical theta axiom {root}: {axioms}"
  for root in #[``power_correction, ``theta_deviation, ``theta_strict,
      ``table20_theta, ``strict_source_update] do
    let some (.thmInfo info) := env.find? root | throwError m!"Missing canonical theta {root}"
    for required in ["finite", "band", "main"] do
      unless (leadingUses info.value).any (fun item => item.1==required && item.2) do
        throwError m!"Unused restricted provider or analytic argument {root}: {required}"
  let some (.thmInfo sourceInfo) := env.find? ``psi_0712121
    | throwError "Missing restricted source provider"
  unless sourceInfo.value.getUsedConstants.contains ``RHFrontier.D30.SourceState.psi_0712121 do
    throwError "Actual initialized source-state provider is not used"
  let some (.thmInfo tableInfo) := env.find? ``table20_theta
    | throwError "Missing Table1 restricted consumer"
  unless (leadingUses tableInfo.value).any (fun item => item.1=="table" && item.2) do
    throwError "Signed Table1 argument is not used"
  logInfo "CANONICAL_D30_STATE_AUDIT_PASS roots=9 finite-band-main-arguments=15 table-argument=1 actual-initialized-source-edge=1 no-full-band-substitution"

end RHFrontier.NetworkD30State
