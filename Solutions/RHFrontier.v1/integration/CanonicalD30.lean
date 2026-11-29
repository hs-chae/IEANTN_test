/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FinitePsiSource.v2.Conclusions
import IEANTN.Nodes.FinitePsiThetaFrontier.v2.Conclusions
import IEANTN.Nodes.FinitePsiThetaTransfer.v1.Conclusions
import D30SourceFinal
import Lean

namespace RHFrontier.NetworkD30
open Real

theorem psi_08032351 : FinitePsiSource.v2.psi_08032351 := by
  intro x hx hX
  exact RHFrontier.D30.Source.psi_08032351 hx hX

theorem power_correction (transfer : FinitePsiThetaTransfer.v1.correction_schema)
    (finite : FinitePsiSource.v2.psi_08032351) :
    FinitePsiThetaFrontier.v2.power_correction := by
  intro x hx hX
  exact transfer (8032351 / 10000000)
    (fun t ht hT => finite t ht (by linarith only [hT])) x hx hX

theorem exact_gain (gain : FinitePsiThetaTransfer.v1.exact_update) :
    FinitePsiThetaFrontier.v2.exact_gain := by
  intro x hx
  have hg := gain (81 / 100) (8032351 / 10000000) x hx
  norm_num only [show (81 / 100 : ℝ) - 8032351 / 10000000 = 67649 / 10000000 by norm_num]
    at hg
  exact hg

theorem theta_deviation (transfer : FinitePsiThetaTransfer.v1.theta_schema)
    (finite : FinitePsiSource.v2.psi_08032351) :
    FinitePsiThetaFrontier.v2.theta_deviation := by
  intro x hx hX
  exact transfer (8032351 / 10000000)
    (fun t ht hT => finite t ht (by linarith only [hT])) x hx hX

theorem theta_strict (transfer : FinitePsiThetaTransfer.v1.strict_update_schema)
    (finite : FinitePsiSource.v2.psi_08032351) :
    FinitePsiThetaFrontier.v2.theta_strict := by
  intro x hx hX
  exact transfer (81 / 100) (8032351 / 10000000) (by norm_num)
    (fun t ht hT => finite t ht (by linarith only [hT])) x hx hX

theorem table20_theta (transfer : FinitePsiThetaTransfer.v1.table20_schema)
    (finite : FinitePsiSource.v2.psi_08032351) :
    FinitePsiThetaFrontier.v2.table20_theta := by
  intro x hx hX
  exact transfer (8032351 / 10000000)
    (fun t ht hT => finite t ht (by linarith only [hT])) x hx hX

theorem exact_previous_source_gain (gain : FinitePsiThetaTransfer.v1.exact_update) :
    FinitePsiThetaFrontier.v2.exact_previous_source_gain := by
  intro x hx
  have hg := gain (8033 / 10000) (8032351 / 10000000) x hx
  norm_num only [show (8033 / 10000 : ℝ) - 8032351 / 10000000 = 649 / 10000000 by norm_num]
    at hg
  exact hg



#print axioms psi_08032351

#print axioms power_correction

#print axioms exact_gain

#print axioms theta_deviation

#print axioms theta_strict

#print axioms table20_theta

#print axioms exact_previous_source_gain

open Lean in
private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString, body.hasLooseBVar 0) :: leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``RHFrontier.NetworkD30.psi_08032351,
    ``RHFrontier.NetworkD30.power_correction,
    ``RHFrontier.NetworkD30.exact_gain,
    ``RHFrontier.NetworkD30.theta_deviation,
    ``RHFrontier.NetworkD30.theta_strict,
    ``RHFrontier.NetworkD30.table20_theta,
    ``RHFrontier.NetworkD30.exact_previous_source_gain]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected canonical D30 axiom {root}: {axioms}"
  let some (.thmInfo sourceInfo) := env.find? ``RHFrontier.NetworkD30.psi_08032351
    | throwError "Missing source-first numerical provider"
  unless sourceInfo.value.getUsedConstants.contains ``RHFrontier.D30.Source.psi_08032351 do
    throwError "Actual source-first facade is not consumed"
  for root in #[``RHFrontier.NetworkD30.power_correction, ``RHFrontier.NetworkD30.theta_deviation, ``RHFrontier.NetworkD30.theta_strict,
      ``RHFrontier.NetworkD30.table20_theta] do
    let some (.thmInfo info) := env.find? root | throwError m!"Missing D30 generic consumer {root}"
    for required in ["transfer", "finite"] do
      unless (leadingUses info.value).any (fun item => item.1==required && item.2) do
        throwError m!"Canonical D30 argument unused {root}: {required}"
  logInfo "CANONICAL_D30_AUDIT_PASS roots=7 facade-edge=1 generic-and-finite-arguments=8 no-new-analytic-proof no-native"

end RHFrontier.NetworkD30
