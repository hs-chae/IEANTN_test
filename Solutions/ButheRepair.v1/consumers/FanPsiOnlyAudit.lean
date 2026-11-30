/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FanPsiOnly
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Elab Command
namespace ButheRepair.FanPomerance.PsiOnlyFinal.Audit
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
  let roots := #[`ButheRepair.FanPomerance.PsiOnlyFinal.all_range_epsilon,
    `ButheRepair.FanPomerance.PsiOnlyFinal.uniform_budget,
    `ButheRepair.FanPomerance.PsiOnlyFinal.all_range_equation23,
    `ButheRepair.FanPomerance.PsiOnlyFinal.after_steps,
    `ButheRepair.FanPomerance.PsiOnlyFinal.original_iteration_conclusion,
    `ButheRepair.FanPomerance.PsiOnlyFinal.phi_le_exact_budget,
    `ButheRepair.FanPomerance.PsiOnlyFinal.phi_lt_decimal]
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
  let actual := closure env [`ButheRepair.FanPomerance.PsiOnlyFinal.original_iteration_conclusion]
  for name in #[`ButheRepair.PsiOnly.theta_le_self,
      `ButheRepair.PsiOnly.prime_left_strict_21,
      `ButheRepair.FanPomerance.Finite.Actual.small_epsilon,
      `ButheRepair.FanPomerance.Final.large_epsilon_factor,
      `ButheRepair.FanPomerance.IterationBudget.original_iteration_conclusion] do
    unless actual.contains name do throwError m!"Missing actual source/psi-only/counting composition: {name}"
  logInfo "FAN_PSI_ONLY_AUDIT_PASS source_verified_finite_provider actual_prime_left_limit actual_Phi_counting global_psi_plus_BKLNW_and_original_base_largeU no_eq6_2 no_Table1 no_native no_sorry"

end ButheRepair.FanPomerance.PsiOnlyFinal.Audit

#print axioms ButheRepair.FanPomerance.PsiOnlyFinal.all_range_epsilon
#print axioms ButheRepair.FanPomerance.PsiOnlyFinal.uniform_budget
#print axioms ButheRepair.FanPomerance.PsiOnlyFinal.all_range_equation23
#print axioms ButheRepair.FanPomerance.PsiOnlyFinal.after_steps
#print axioms ButheRepair.FanPomerance.PsiOnlyFinal.original_iteration_conclusion
#print axioms ButheRepair.FanPomerance.PsiOnlyFinal.phi_le_exact_budget
#print axioms ButheRepair.FanPomerance.PsiOnlyFinal.phi_lt_decimal
