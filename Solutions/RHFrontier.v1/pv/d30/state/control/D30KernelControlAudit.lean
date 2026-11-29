/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30RestrictedKernelControl
import Lean
set_option autoImplicit false
set_option maxHeartbeats 0

example {x : ℝ} (hx : 2000 ≤ x) (hX : x < 12001) :
    |Chebyshev.psi x-x| ≤ (712121/1000000:ℝ)*Real.sqrt x :=
  RHFrontier.D30.KernelControl.psi_0712121 hx hX

open Lean in
private def kernelControlClosure (root : Name) : Lean.Elab.Command.CommandElabM (Array Name) := do
  let mut todo := [root]
  let mut seen : Std.HashSet Name := {}
  let mut result := #[]
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    unless seen.contains name do
      seen := seen.insert name
      result := result.push name
      let info ← getConstInfo name
      todo := info.type.getUsedConstants.toList ++ todo
      if let some value := info.value? true then
        todo := value.getUsedConstants.toList ++ todo
  return result

open Lean in
run_cmd do
  for root in #[``RHFrontier.D30.KernelControl.endpoints_of_enclosure,
      ``RHFrontier.D30.KernelControl.psi_0712121] do
    let axioms ← Lean.collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError m!"Unapproved matched-control axiom {root} = {axioms}"
    logInfo m!"D30_KERNEL_CONTROL_AXIOMS {root} = {axioms}"
  let names ← kernelControlClosure ``RHFrontier.D30.KernelControl.psi_0712121
  for name in names do
    let text := name.toString
    for blocked in #["Psi2.Source.", "Psi2.Run.", "Psi2.Verified.",
        "RHFrontier.D30.Initialized.", "RHFrontier.D30.State.",
        "RHFrontier.D30.SourceState.", "GoldbachDirect."] do
      if text.startsWith blocked then
        throwError m!"Matched control still consumes a C-source component: {name}"
  for required in #[``Psi2.ledger_spec, ``Psi2.floor_endpoint_transfer,
      ``RHFrontier.D30.Postprocess.all_cells,
      ``RHFrontier.D30.KernelControl.endpoints_of_enclosure] do
    unless names.contains required do
      throwError m!"Matched control omitted shared mathematical data: {required}"
    logInfo m!"D30_KERNEL_CONTROL_SHARED_COMPONENT {required}"
  let finite := names.filter (fun n =>
    n.getPrefix == `RHFrontier.D30.Postprocess.Data && n.getString!.startsWith "b")
  unless finite.size == 120 do
    throwError m!"Expected the same120 kernel-only blocks, got {finite.size}"
  logInfo m!"D30_KERNEL_CONTROL_NO_C_SOURCE_TYPE_VALUE_CLOSURE constants{names.size}"
  logInfo "D30_MATCHED_KERNEL_CONTROL_PASS roots2 shared_components4 same_finite_blocks120"
