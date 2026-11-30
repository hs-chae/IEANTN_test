/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import PsiOnlyTheta
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Elab Command
namespace ButheRepair.PsiOnly.Audit
private def value? : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none
private partial def closure (env : Environment) (queue : List Name) (seen : NameSet := {}) : NameSet :=
  match queue with
  | [] => seen
  | n::rest =>
    if seen.contains n then closure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => closure env rest seen
      | some info =>
        let deps := info.type.getUsedConstants.toList ++
          ((value? info).map (fun v => v.getUsedConstants.toList)).getD []
        closure env (deps ++ rest) seen
run_cmd do
  let env ← getEnv
  let roots := #[`ButheRepair.PsiOnly.lower_from_global,
    `ButheRepair.PsiOnly.upper_from_global,
    `ButheRepair.PsiOnly.theta_le_self,
    `ButheRepair.PsiOnly.prime_left_strict_21]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError m!"Unexpected psi-only axiom: {root}: {axioms}"
    let used := closure env [root]
    for bad in #[`sorryAx,`Lean.ofReduceBool,`Lean.trustCompiler,
        `Buthe.v1.theorem_2_theta,`ButheNumerics.v1.eq_6_2,
        `Buthe.v1.table_1_interval_bounds,`ButheRepair.Analytic.FinitePsiBand] do
      if used.contains bad then throwError m!"Extra input survived in psi-only proof: {root}: {bad}"
    logInfo m!"PSI_ONLY_STD3_NO_FINITE_PSI_NO_TABLE {root} {axioms}"
  let actual := closure env [`ButheRepair.PsiOnly.prime_left_strict_21]
  for name in #[`ButheRepair.Finite.prime_left_strict_21,
      `ButheRepair.PsiOnly.upper_from_global,
      `ButheRepair.Coefficient.bound_at_open_cell_limit] do
    unless actual.contains name do throwError m!"Missing actual finite/left-limit composition: {name}"
  logInfo "PSI_ONLY_AUDIT_PASS source_verified_finite_provider actual_prime_left_limit global_psi_only no_eq6_2 no_Table1 no_native no_sorry"
end ButheRepair.PsiOnly.Audit
