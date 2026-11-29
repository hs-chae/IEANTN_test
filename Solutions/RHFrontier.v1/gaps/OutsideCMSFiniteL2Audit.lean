/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import OutsideCMSFiniteL2
import Lean
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Lean Elab Command
private def proofValue? : ConstantInfo → Option Expr
  | .thmInfo info => some info.value
  | .defnInfo info => some info.value
  | _ => none
private partial def valueClosure (env : Environment) (queue : List Name)
    (visited : NameSet := {}) : NameSet :=
  match queue with
  | [] => visited
  | name::rest =>
    if visited.contains name then valueClosure env rest visited
    else
      let visited := visited.insert name
      match env.find? name with
      | some info => match proofValue? info with
        | some value => valueClosure env (value.getUsedConstants.toList ++ rest) visited
        | none => valueClosure env rest visited
      | none => valueClosure env rest visited
private partial def leadingUses : Expr → List (String × Bool)
  | .lam name _ body _ => (name.toString,body.hasLooseBVar 0)::leadingUses body
  | .mdata _ body => leadingUses body
  | _ => []
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for root in #[`RHFrontier.FiniteL2.schur_quadratic,
    `RHFrontier.FiniteL2.integral_square_sum_le,
    `RHFrontier.FiniteL2.integral_cos_frequency_bound,
    `RHFrontier.FiniteL2.integral_cos_product_length,
    `RHFrontier.FiniteL2.integral_cos_product_spacing,
    `RHFrontier.FiniteL2.cosine_majorant_nonneg,
    `RHFrontier.FiniteL2.cosine_majorant_symmetric,
    `RHFrontier.FiniteL2.cosine_majorant_gram,
    `RHFrontier.FiniteL2.finite_cosine_square_integral_le,
    `RHFrontier.FiniteL2.finite_multiplicity_cosine_l2,
    `RHFrontier.FiniteL2.cms_density_upper,
    `RHFrontier.FiniteL2.cms_local_zero_count,
    `RHFrontier.FiniteL2.cms_finite_positive_bin] do
    let axioms ← collectAxioms root
    unless axioms.all allowed.contains do throwError "Nonstandard finite-L2 axiom {root}: {axioms}"
    logInfo m!"FINITE_L2_AXIOMS {root}: {axioms}"
  for (parent,child) in #[(`RHFrontier.FiniteL2.integral_square_sum_le, `RHFrontier.FiniteL2.schur_quadratic),
    (`RHFrontier.FiniteL2.integral_cos_product_spacing, `RHFrontier.FiniteL2.integral_cos_frequency_bound),
    (`RHFrontier.FiniteL2.cosine_majorant_gram, `RHFrontier.FiniteL2.integral_cos_product_length),
    (`RHFrontier.FiniteL2.cosine_majorant_gram, `RHFrontier.FiniteL2.integral_cos_product_spacing),
    (`RHFrontier.FiniteL2.finite_cosine_square_integral_le, `RHFrontier.FiniteL2.integral_square_sum_le),
    (`RHFrontier.FiniteL2.finite_cosine_square_integral_le, `RHFrontier.FiniteL2.cosine_majorant_gram),
    (`RHFrontier.FiniteL2.finite_multiplicity_cosine_l2, `RHFrontier.FiniteL2.finite_cosine_square_integral_le),
    (`RHFrontier.FiniteL2.cms_local_zero_count, `RHFrontier.FiniteL2.cms_density_upper),
    (`RHFrontier.FiniteL2.cms_local_zero_count, `RH080Next.Explicit.ZeroSummation.cmsQ_hasDerivAt),
    (`RHFrontier.FiniteL2.cms_finite_positive_bin, `RHFrontier.FiniteL2.cms_local_zero_count)] do
    let some info := env.find? parent | throwError "Missing parent {parent}"
    let some value := proofValue? info | throwError "Missing proof {parent}"
    unless value.getUsedConstants.contains child do throwError "Missing finite-L2 edge {parent}->{child}"
    logInfo m!"FINITE_L2_EDGE {parent}->{child}"
  for (root,arguments) in #[(`RHFrontier.FiniteL2.finite_multiplicity_cosine_l2, #["hRow"]),
      (`RHFrontier.FiniteL2.cms_local_zero_count, #["hCount"]),
      (`RHFrontier.FiniteL2.cms_finite_positive_bin, #["hCount", "hs"])] do
    let some info := env.find? root | throwError "Missing theorem {root}"
    let some value := proofValue? info | throwError "Missing proof {root}"
    for argument in arguments do
      unless (leadingUses value).any (fun x => x.1 == argument && x.2) do
        throwError "Quantified input not consumed {root}/{argument}"
  logInfo "FINITE_L2_AUDIT_PASS 13Std3roots 10edges actual-count-input-consumed NO_NEW_PRIME_BOUND NO_NEW_AXIOMS NO_NATIVE"
