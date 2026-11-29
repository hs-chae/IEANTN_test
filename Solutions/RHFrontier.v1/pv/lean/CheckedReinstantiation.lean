/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import Lean

/-! Untrusted proof-term proposer. Every emitted declaration is submitted through
Lean's ordinary checked `addDecl`; kernel checking cannot be disabled. This is
not an axiom, an execution oracle, or a proof that any supplied replacement is
correct. An invalid transported proof is rejected by the kernel. -/
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option debug.skipKernelTC false
namespace RHFrontier.CheckedReinstantiation
open Lean

abbrev Graph := NameMap (List Name)
abbrev Renaming := NameMap Name

private def body? : ConstantInfo → Option Expr
  | .defnInfo i => some i.value
  | .thmInfo i => some i.value
  | .opaqueInfo i => some i.value
  | _ => none

private def dependencies (info : ConstantInfo) : List Name :=
  let ordinary := info.type.getUsedConstants.toList ++
    ((body? info).map (fun v => v.getUsedConstants.toList)).getD []
  match info with
  | .inductInfo i => i.all ++ i.ctors ++ ordinary
  | .ctorInfo i => i.induct :: ordinary
  | .recInfo i => i.all ++ ordinary
  | _ => ordinary

private partial def collect (env : Environment) (eligible : Name → Bool)
    (pending : List Name) (graph : Graph := {}) : Graph :=
  match pending with
  | [] => graph
  | name :: rest =>
    if graph.contains name || !eligible name then collect env eligible rest graph else
      match env.find? name with
      | none => collect env eligible rest (graph.insert name [])
      | some info =>
        let deps := (dependencies info).filter eligible
        collect env eligible (deps ++ rest) (graph.insert name deps)

private def affected (graph : Graph) (seeds : Renaming) : NameSet := Id.run do
  let mut result : NameSet := {}
  for (n, _) in seeds do result := result.insert n
  let count := graph.foldl (fun a _ _ => a + 1) 0
  for _ in List.range (count + 1) do
    let old := result
    for (n, deps) in graph do
      if deps.any result.contains then result := result.insert n
    if old.toList == result.toList then break
  return result

private def rename (freshPrefix : Name) (seeds : Renaming) (changed : NameSet)
    (name : Name) : Name :=
  (seeds.find? name).getD (if changed.contains name then freshPrefix ++ name else name)

private partial def rewrite (ren : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const name levels => some (.const (ren name) levels)
    | .proj name index value => some (.proj (ren name) index (rewrite ren value))
    | _ => none

private def group (env : Environment) (name : Name) : Name :=
  match env.find? name with
  | some (.ctorInfo i) => i.induct
  | some (.recInfo i) => i.all.headD name
  | _ => name

private partial def schedule (env : Environment) (graph : Graph) (changed : NameSet)
    (seeds : Renaming) (pending : List Name) (seen : NameSet := {})
    (order : List Name := []) : NameSet × List Name :=
  match pending with
  | [] => (seen, order)
  | name :: rest =>
    let name := group env name
    if seen.contains name || seeds.contains name || !changed.contains name then
      schedule env graph changed seeds rest seen order
    else
      let seen := seen.insert name
      let related := match env.find? name with
        | some (.inductInfo i) => i.all ++ i.ctors
        | _ => [name]
      let deps := related.flatMap (fun n => (graph.find? n).getD [])
      let (seen, order) := schedule env graph changed seeds deps seen order
      schedule env graph changed seeds rest seen (order ++ [name])

/-- Propose a fresh copy of the root's affected application declarations. Every
new constructor, definition and theorem is kernel checked. Existing replacements
are ordinary constants whose own statements/proofs must be audited separately.
The returned name is a proposal, not a claim that its statement matches an ANT
contract; the final application must type-check that exact contract explicitly. -/
def instantiate (eligible : Name → Bool) (freshPrefix root : Name)
    (seeds : Renaming) : CoreM Name := do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "Checked reinstantiation requires enabled kernel type checking"
  let original ← getEnv
  let graph := collect original eligible [root]
  let changed := affected graph seeds
  let ren := rename freshPrefix seeds changed
  let (_, order) := schedule original graph changed seeds [root]
  for name in order do
    if (← getEnv).contains (ren name) then
      throwError "Fresh declaration already exists: {ren name}"
    let some info := original.find? name | throwError "Missing original declaration {name}"
    let ty := rewrite ren info.type
    let declaration ← match info with
      | .defnInfo i => do
        unless i.safety == .safe do throwError "Unsafe/partial definition not copied: {name}"
        pure <| Declaration.defnDecl { i with name := ren name, type := ty, value := rewrite ren i.value, all := i.all.map ren }
      | .thmInfo i => pure <| Declaration.thmDecl { i with name := ren name, type := ty, value := rewrite ren i.value, all := i.all.map ren }
      | .opaqueInfo i => do
        if i.isUnsafe then throwError "Unsafe opaque declaration not copied: {name}"
        pure <| Declaration.opaqueDecl { i with name := ren name, type := ty, value := rewrite ren i.value, all := i.all.map ren }
      | .inductInfo i => do
        if i.isUnsafe || i.numNested != 0 then
          throwError "Unsafe/nested datatype needs explicit reconstruction: {name}"
        let mut types : List InductiveType := []
        for t in i.all do
          let some (.inductInfo ti) := original.find? t |
            throwError "Missing mutual inductive {t}"
          let mut ctors : List Constructor := []
          for c in ti.ctors do
            let some ci := original.find? c | throwError "Missing constructor {c}"
            ctors := ctors ++ [{name := ren c, type := rewrite ren ci.type}]
          types := types ++ [{name := ren t, type := rewrite ren ti.type, ctors}]
        pure <| Declaration.inductDecl i.levelParams i.numParams types false
      | _ => throwError "Unsupported declaration kind; no axiom may be copied: {name}"
    try
      -- Ordinary addDecl may schedule its check asynchronously. Force the same
      -- declaration through the synchronous checked kernel entry first, so the
      -- following success message is evidence of an already finished check.
      let opts ← getOptions
      let env ← getEnv
      match env.addDeclCore (Core.getMaxHeartbeats opts).toUSize
          (maxRecDepth.get opts).toUSize declaration none true with
      | .ok _ => pure ()
      | .error exception => throwKernelException exception
      addDecl declaration
    catch exception =>
      logError m!"REINSTANTIATION_REJECTED {name} -> {ren name}\nProposed type: {ty}"
      throw exception
    logInfo m!"REINSTANTIATED_KERNEL_CHECKED {name} -> {ren name}"
  return ren root

end RHFrontier.CheckedReinstantiation
