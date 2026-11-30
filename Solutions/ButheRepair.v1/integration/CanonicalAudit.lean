/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Solution
import Lean

/-! Compare actual canonical types with generated Challenges in a SEPARATE
environment. Those statement placeholders never enter the solution environment
or any mathematical proof. Then audit the actual positive proof closures. -/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open Lean Elab Command
namespace ButheRepair.CanonicalAudit

private def proofValue? : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none

private partial def dependencyClosure (env : Environment) (queue : List Name)
    (seen : NameSet := {}) : NameSet :=
  match queue with
  | [] => seen
  | name::rest =>
    if seen.contains name then dependencyClosure env rest seen
    else
      let seen := seen.insert name
      match env.find? name with
      | none => dependencyClosure env rest seen
      | some info =>
        let typeDeps := info.type.getUsedConstants.toList
        let valueDeps := (proofValue? info).map (fun value => value.getUsedConstants.toList)
        dependencyClosure env (typeDeps ++ valueDeps.getD [] ++ rest) seen

private def padded (width n : Nat) : String :=
  let text := toString n
  String.ofList (List.replicate (width-text.length) '0') ++ text

run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `IEANTN.Nodes.ButheRepair.v1.Challenge then
    throwError "Statement-type fixture was imported into the actual proof environment"
  let expectedEnv ← liftIO <| importModules
    #[{module := `IEANTN.Nodes.ButheRepair.v1.Challenge}] {} 0
  let roots := #[`ButheRepair.v1.challenge_counterexample,
    `ButheRepair.v1.challenge_finite_upper_195,
    `ButheRepair.v1.challenge_finite_lower_005,
    `ButheRepair.v1.challenge_optimum_bracket,
    `ButheRepair.v1.challenge_finite_exact_optimum,
    `ButheRepair.v1.challenge_finite_least_onset,
    `ButheRepair.v1.challenge_global_upper_195,
    `ButheRepair.v1.challenge_global_lower_005,
    `ButheRepair.v1.challenge_global_exact_optimum,
    `ButheRepair.v1.challenge_global_least_onset,
    `ButheRepair.v1.challenge_lee_finite_bridge,
    `ButheRepair.v1.challenge_axler_prime_interval,
    `ButheRepair.v1.challenge_lp_weighted_block,
    `ButheRepair.v1.challenge_lp_sigma1_half_block,
    `ButheRepair.v1.challenge_fan_equation23,
    `ButheRepair.v1.challenge_fan_rough_241,
    `ButheRepair.v1.challenge_fan_epsilon_budget,
    `ButheRepair.v1.challenge_fan_rough_from_budget]
  for root in roots do
    let some actual := env.find? root | throwError m!"Missing actual solution: {root}"
    let some expected := expectedEnv.find? root | throwError m!"Missing generated type: {root}"
    unless ← liftTermElabM (Meta.withTransparency .all (Meta.isDefEq actual.type expected.type)) do
      throwError m!"Canonical generated/actual type mismatch: {root}"
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError m!"Unexpected actual solution axiom: {root}: {axioms}"
    logInfo m!"CANONICAL_EXACT_TYPE_STD3 {root} {axioms}"
  let used := dependencyClosure env roots.toList
  for bad in #[`sorryAx,`Lean.ofReduceBool,`Lean.trustCompiler,`Buthe.v1.theorem_2_theta] do
    if used.contains bad then throwError m!"Forbidden positive dependency: {bad}"
  let required := #[`ButheRepair.ThetaPV.actual_source_syntax,
    `GoldbachDirect.Correspondence.supportedProgramSyntax_sound,
    `GoldbachDirect.Correspondence.preprocessingAccepted_sound,
    `ButheRepair.ThetaPV.Verified.actual_main_output,
    `ButheRepair.ThetaPV.Execution.chunk_spec,
    `ButheRepair.ThetaPV.Model.ledger_bounds,
    `ButheRepair.MomentPV.actual_source_syntax,
    `ButheRepair.MomentPV.Execution.derivation_adequate,
    `ButheRepair.MomentPV.Execution.moment_execution_correct,
    `ButheRepair.MomentPV.Execution.moment_loop_run,
    `ButheRepair.MomentPV.Execution.is_prime_call,
    `ButheRepair.LogPV.actual_source_syntax,
    `ButheRepair.LogPV.Execution.derivation_adequate,
    `ButheRepair.LogPV.Execution.endpoint_call,
    `ButheRepair.LogPV.Execution.log_call,
    `ButheRepair.LogPV.Execution.atanh_call,
    `ButheRepair.LogPV.Math.logLower_spec_1e7,
    `ButheRepair.BlockChain.source_step,
    `ButheRepair.BlockChain.update_band,
    `ButheRepair.BlockChain.real_upper,
    `ButheRepair.BlockChain.real_lower,
    `ButheRepair.ThetaGrid.full_segment,
    `ButheRepair.ThetaPV.Verified.source_state2000,
    `ButheRepair.ThetaPV.Verified.source_state2100,
    `ButheRepair.FanPomerance.Final.all_range_epsilon,
    `ButheRepair.FanPomerance.Iteration.stage_successor,
    `ButheRepair.FanPomerance.RealCounts.closed_of_open,
    `ButheRepair.FanPomerance.RealCounts.prime_left_of_closed,
    `ButheRepair.FanPomerance.RealCounts.real_buchstab,
    `ButheRepair.FanPomerance.Buchstab.phi_buchstab,
    `ButheRepair.AxlerPrimeInterval.actual_prime_in_interval,
    `ButheRepair.Axler.axler_piecewise,
    `ButheRepair.FanPsiOnlyCanonical.uniform_budget,
    `ButheRepair.FanPsiOnlyCanonical.rough_from_budget,
    `ButheRepair.FanPomerance.PsiOnlyFinal.uniform_budget,
    `ButheRepair.PsiOnly.prime_left_strict_21,
    `ButheRepair.FanPomerance.IterationBudget.original_iteration_conclusion]
  for name in required do
    unless used.contains name do throwError m!"Missing actual source/math consumer edge: {name}"
  -- Phi and roughPrimeCount are definitionally identical. The exact generated
  -- type comparison above checks their identification; elaboration can erase
  -- the named rfl lemma, so its name is not a required value dependency.
  let phiAxioms ← collectAxioms `ButheRepair.FanCanonical.phi_eq
  unless phiAxioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
    throwError "Unexpected counting-definition adapter axiom"
  for i in [:13398] do
    let name := ("ButheRepair.PackedGrid.block_" ++ padded 5 i).toName
    unless used.contains name do throwError m!"Unused prime-block numerical fact: {name}"
  for i in [:105] do
    let name := ("ButheRepair.ThetaGrid.Chunk" ++ padded 3 i ++ ".segment").toName
    unless used.contains name do throwError m!"Unused all-real grid segment: {name}"
  let improved := dependencyClosure env
    [`ButheRepair.v1.challenge_fan_epsilon_budget,
     `ButheRepair.v1.challenge_fan_rough_from_budget]
  for bad in #[`ButheNumerics.v1.eq_6_2,`ButheRepair.Analytic.FinitePsiBand,
      `Buthe.v1.table_1_interval_bounds,`Buthe.v1.theorem_2_theta,
      `sorryAx,`Lean.ofReduceBool,`Lean.trustCompiler] do
    if improved.contains bad then throwError m!"Forbidden improved Fan dependency: {bad}"
  logInfo "BUTHE_CANONICAL_AUDIT_PASS exact_types=18 standard_axioms_only independent_syntax actual_C_execution all13398_prime_blocks all105_real_segments actual_four_paper_consumers no_native no_sorry no_refuted_theta"
end ButheRepair.CanonicalAudit
