import OriginalClosure.FFTNativeSuffix
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean Meta Elab Command
private partial def values (env : Environment) (pending : List Name) (seen : NameSet) : NameSet :=
  match pending with
  | [] => seen
  | n :: rest =>
    if seen.contains n then values env rest seen else
    let more := ((env.find? n).bind (·.value? true)).map (·.getUsedConstants.toList)
    values env (more.getD [] ++ rest) (seen.insert n)

private def requirePaths (root : Name) (required forbidden : List Name) : MetaM Unit := do
  let found := values (← getEnv) [root] {}
  for n in required do
    unless found.contains n do throwError "missing proof value path {root} to {n}"
    logInfo m!"VALUE PATH {root} to {n}"
  for n in forbidden do
    if found.contains n then throwError "old closed endpoint in proof of {root}: {n}"

run_cmd liftTermElabM do
  let group := `OriginalClosure.FFTApplication
  let roots := [group ++ `executable_guard_and_result,group ++ `original_guard_step,group ++ `fetchedGuard,
    group ++ `fetched_readback,group ++ `checked_guard_and_result,group ++ `readback,group ++ `mixed_agrees,
    group ++ `reaches_guard,group ++ `two_store_frame,group ++ `taken]
  for root in roots do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom {root}: {axs}"
    let decl ← getConstInfo root
    logInfo m!"CHECKED {root}: {decl.type}\nAXIOMS {axs}"
  requirePaths (group ++ `checked_guard_and_result)
    [group ++ `mixed_agrees,group ++ `text_at_guard,group ++ `prefix4944,group ++ `two_store_frame,
     group ++ `signedFinite,group ++ `taken,group ++ `readback,`OriginalClosure.FFTMask.native_action,
     `OriginalClosure.Logical.normalized_action,`OriginalClosure.Logical.mask_for_all,
     `SemanticFP.FFTError.enclosures,`SemanticFP.FFTError.polynomial,`SemanticFP.Guard.selection,
     `SemanticFP.RoundSource.round_agrees,`SemanticFP.RegisterSource.a64_eq,
     `SemanticFP.UnpackSource.project_zero]
    [`FFTWPoly.ExactEndpoint.mathematical_endpoint,`SemanticFP.FFTError.vectorPolynomial,
     `SemanticFP.FFTError.scalarPolynomial]
  requirePaths (group ++ `executable_guard_and_result)
    [group ++ `fetchedGuard,group ++ `fetched_agrees,group ++ `original_guard_step,group ++ `fetched_readback,
     `HOLBridge.DeepMind.step_of_fetch,group ++ `taken,`SemanticFP.FFTError.enclosures,
     `SemanticFP.FFTError.polynomial,`SemanticFP.RoundSource.round_agrees,`SemanticFP.RegisterSource.a64_eq]
    [`FFTWPoly.ExactEndpoint.mathematical_endpoint,`SemanticFP.FFTError.vectorPolynomial]

  let suffix := `OriginalClosure.FFTNativeSuffix
  for root in [suffix ++ `result,suffix ++ `original,suffix ++ `lift,suffix ++ `returned,suffix ++ `final_pc] do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    logInfo m!"CHECKED {root}: {(← getConstInfo root).type}\nAXIOMS {axs}"
  requirePaths (suffix ++ `result)
    [suffix ++ `lift,suffix ++ `original,suffix ++ `returned,suffix ++ `coeff,
     group ++ `reaches_guard,`Arm64.CpuProgram.fetchMem,`Arm64.execInstPure,
     `SemanticFP.FFTError.enclosures,`SemanticFP.FFTError.polynomial,`SemanticFP.produced_word]
    [group ++ `checked_guard_and_result,group ++ `fetched_readback,
     `SemanticFP.FFTError.vectorPolynomial,`FFTWPoly.ExactEndpoint.mathematical_endpoint]
