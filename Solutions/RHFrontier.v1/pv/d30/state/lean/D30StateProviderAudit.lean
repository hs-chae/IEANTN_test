/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30StateProvider
import Lean
open Lean in
run_cmd do
  let edges := #[( ``RHFrontier.D30.State.actual_source_projection, ``RHFrontier.D30.State.chunk_take),
    (``RHFrontier.D30.State.actual_source_projection, ``RHFrontier.D30.State.all_source_cells),
    (``RHFrontier.D30.State.all_source_cells, ``RHFrontier.D30.State.chunk_append),
    (``RHFrontier.D30.State.projection_values, ``Psi2.Run.chunk_spec),
    (``RHFrontier.D30.State.projection_values, ``Psi2.checkBlock_spec),
    (``RHFrontier.D30.State.projection_source_trace, ``RHFrontier.D30.State.chunk_source_trace),
    (``Psi2.Run.goodStep, ``Psi2.Run.expr),
    (``Psi2.Run.goodStep, ``Psi2.Run.stmt),
    (``Psi2.Run.goodStep, ``Psi2.Source.cellCond),
    (``Psi2.Run.goodStep, ``Psi2.Source.cellBody)]
  for (parent,child) in edges do
    let info ← getConstInfo parent
    let some value := info.value? true | throwError m!"No value {parent}"
    unless value.getUsedConstants.contains child do
      throwError m!"Missing value edge {parent} to {child}"
    logInfo m!"D30_STATE_SOURCE_EDGE {parent} to {child}"
  let info ← getConstInfo ``RHFrontier.D30.State.all_source_cells
  let some value := info.value? true | throwError "No complete source trace value"
  for j in List.range 120 do
    let name := Name.mkSimple ("b" ++ toString (2+100*j))
    let child := `Psi2.Verified ++ name
    unless value.getUsedConstants.contains child do
      throwError m!"Missing original source block {child}"
  logInfo "D30_STATE_PROVIDER_DIRECT_COUPLING_PASS edges10 original_source_blocks120"
