/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import IEANTN.Nodes.FinitePsiThetaTransfer.v1.Conclusions
import IEANTN.Nodes.FinitePsiSource.v1.Conclusions
import FinitePsiThetaParametric
import Lean

namespace RHFrontier.NetworkFinitePsiThetaTransfer
open Real PNT.FinitePsiTheta

theorem correction_schema (band : ButheNumerics.v1.eq_6_2)
    (main : Buthe.v1.theorem_2_psi) : FinitePsiThetaTransfer.v1.correction_schema := by
  intro γ finite x hx hX
  change Complete.fullMass γ x ≤ Chebyshev.psi x - Chebyshev.theta x
  exact Parametric.correction finite band main hx hX

theorem theta_schema (mass : FinitePsiThetaTransfer.v1.correction_schema)
    (main : Buthe.v1.theorem_2_psi) : FinitePsiThetaTransfer.v1.theta_schema := by
  intro γ finite x hx hX
  have hp := mass γ finite x hx hX
  have hm := (abs_le.mp (main x (by norm_num at hx; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX]))).1
  change FinitePsiThetaFrontier.v1.mass γ x - (94 / 100 : ℝ) * sqrt x ≤
    x - Chebyshev.theta x
  linarith only [hp, hm]

theorem table20_schema (mass : FinitePsiThetaTransfer.v1.correction_schema)
    (table : Buthe.v1.table_1_interval_bounds) : FinitePsiThetaTransfer.v1.table20_schema := by
  intro γ finite x hx hX
  have hp := mass γ finite x (by norm_num at hx ⊢; linarith only [hx])
    (by norm_num at hX ⊢; linarith only [hX])
  have member : ((20000000000 : ℝ), (-(75 / 100) : ℝ), (64 / 100 : ℝ)) ∈
      Buthe.v1.table_1 := by norm_num [Buthe.v1.table_1]
  have hm := (table _ member x hx (by norm_num; exact hX)).1
  have divided := (le_div_iff₀ (sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hx))).mp hm
  linarith only [hp, divided]

theorem exact_update : FinitePsiThetaTransfer.v1.exact_update := by
  intro γold γnew x hx
  change Complete.fullMass γnew x - Complete.fullMass γold x =
    (γold - γnew) * root x 6
  exact Parametric.exact_update_gain γold γnew hx

theorem strict_update_schema (bound : FinitePsiThetaTransfer.v1.theta_schema)
    (gain : FinitePsiThetaTransfer.v1.exact_update) : FinitePsiThetaTransfer.v1.strict_update_schema := by
  intro γold γnew hγ finite x hx hX
  have hb := bound γnew finite x hx hX
  have hg := gain γold γnew x (le_trans (by norm_num) hx)
  have hr : 0 < FinitePsiThetaFrontier.v1.root x 6 :=
    rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hx) _
  have positive := mul_pos (sub_pos.mpr hγ) hr
  constructor
  · unfold FinitePsiThetaFrontier.v1.deviation
    linarith only [hg, positive]
  · exact hb

theorem current_theta (transfer : FinitePsiThetaTransfer.v1.theta_schema)
    (finite : FinitePsiSource.v1.psi_08033) : FinitePsiThetaTransfer.v1.current_theta := by
  intro x hx hX
  exact transfer (8033 / 10000) finite x hx hX

#print axioms correction_schema
#print axioms theta_schema
#print axioms table20_schema
#print axioms exact_update
#print axioms strict_update_schema
#print axioms current_theta

open Lean in
private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString, body.hasLooseBVar 0) :: leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []

open Lean in
private def proofValue? : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none

open Lean in
private partial def valueClosure (env : Environment) (queue : List Name)
    (visited : NameSet := {}) : NameSet :=
  match queue with
  | [] => visited
  | name :: rest =>
    if visited.contains name then valueClosure env rest visited
    else
      let visited := visited.insert name
      match env.find? name with
      | some info => match proofValue? info with
        | some value => valueClosure env (value.getUsedConstants.toList ++ rest) visited
        | none => valueClosure env rest visited
      | none => valueClosure env rest visited

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``RHFrontier.NetworkFinitePsiThetaTransfer.correction_schema,
    ``RHFrontier.NetworkFinitePsiThetaTransfer.theta_schema,
    ``RHFrontier.NetworkFinitePsiThetaTransfer.table20_schema,
    ``RHFrontier.NetworkFinitePsiThetaTransfer.exact_update,
    ``RHFrontier.NetworkFinitePsiThetaTransfer.strict_update_schema,
    ``RHFrontier.NetworkFinitePsiThetaTransfer.current_theta]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains) do
      throwError m!"Unexpected canonical generic theta axiom {root}: {axioms}"
  for root in #[``RHFrontier.NetworkFinitePsiThetaTransfer.correction_schema,
      ``RHFrontier.NetworkFinitePsiThetaTransfer.current_theta] do
    let some (.thmInfo info) := env.find? root | throwError "Missing generic source consumer"
    unless (leadingUses info.value).any (fun item => item.1=="finite" && item.2) do
      throwError m!"Finite provider is not used: {root}"
  for root in #[``RHFrontier.NetworkFinitePsiThetaTransfer.correction_schema,
      ``RHFrontier.NetworkFinitePsiThetaTransfer.exact_update] do
    let closure := valueClosure env [root]
    for specific in #[``RHFrontier.PNT.FinitePsiTheta.Source.source_finite,
        ``RHFrontier.FinitePsiEndpointPV.source_first_psi_08033,
        ``RHFrontier.FinitePsiEndpointPV.actual_endpoint_check] do
      if closure.contains specific then
        throwError m!"Specific old numerical source leaked into generic schema {root}: {specific}"
  logInfo "CANONICAL_THETA_SCHEMA_AUDIT_PASS roots=6 generic-value-source-free finite-inputs-consumed no-native"

end RHFrontier.NetworkFinitePsiThetaTransfer
