/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import FanPsiOnlyCanonical
import IntegerActual
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Elab Command
namespace ButheRepair.FinalAdapters.Audit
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
  let roots := #[`ButheRepair.FanPsiOnlyCanonical.uniform_budget,
    `ButheRepair.FanPsiOnlyCanonical.rough_from_budget,
    `ButheRepair.FanPsiOnlyCanonical.rough_241]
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
  let actual := closure env [`ButheRepair.FanPsiOnlyCanonical.rough_241]
  for name in #[`ButheRepair.FanPsiOnlyCanonical.uniform_budget,
      `ButheRepair.FanPsiOnlyCanonical.rough_from_budget,
      `ButheRepair.FanPomerance.PsiOnlyFinal.uniform_budget,
      `ButheRepair.FanPomerance.IterationBudget.original_iteration_conclusion] do
    unless actual.contains name do throwError m!"Missing actual budget producer/consumer: {name}"
  let integerRoot := `ButheRepair.IntegerActual.theta_upper_integer
  let integerAxioms ← collectAxioms integerRoot
  unless integerAxioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
    throwError m!"Unexpected actual integer axiom: {integerAxioms}"
  let integer := closure env [integerRoot]
  for bad in #[`sorryAx,`Lean.ofReduceBool,`Lean.trustCompiler,`Buthe.v1.theorem_2_theta] do
    if integer.contains bad then throwError m!"Forbidden actual integer dependency: {bad}"
  for name in #[`IEANTN.Bridges.ButheRepair.theta_upper_integer_of_repair,
      `ButheRepair.Global.corrected_195,`ButheRepair.ExactFinite.optimum_bracket] do
    unless integer.contains name do throwError m!"Missing actual integer provider/consumer: {name}"
  logInfo "FINAL_ADAPTERS_AUDIT_PASS actual_budget_producer_consumer_four_root_Fan no_eq6_2 no_Table1 actual_integer_provider_plus_preserved_bridge no_false_theta no_native no_sorry"

end ButheRepair.FinalAdapters.Audit

#print axioms ButheRepair.FanPsiOnlyCanonical.uniform_budget
#print axioms ButheRepair.FanPsiOnlyCanonical.rough_from_budget
#print axioms ButheRepair.FanPsiOnlyCanonical.rough_241
#print axioms ButheRepair.IntegerActual.theta_upper_integer
