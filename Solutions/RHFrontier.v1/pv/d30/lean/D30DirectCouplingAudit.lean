/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier independent verification
-/
import D30SourceFinal
import Lean
open Lean in
run_cmd do
  let edges := #[( ``Psi2.Verified.actual_source_and_bound, ``Psi2.Verified.result),
    (``Psi2.Verified.result, ``Psi2.Verified.all_cells),
    (``Psi2.Verified.all_cells, ``Psi2.Run.extend),
    (``Psi2.Run.extend, ``Psi2.Run.chunk_spec),
    (``Psi2.Run.chunk_spec, ``Psi2.Run.accepted_step),
    (``Psi2.Run.accepted_step, ``Psi2.Run.goodStep),
    (``Psi2.Run.goodStep, ``Psi2.Run.expr),
    (``Psi2.Run.goodStep, ``Psi2.Run.stmt),
    (``Psi2.Run.goodStep, ``Psi2.Source.cellCond),
    (``Psi2.Run.goodStep, ``Psi2.Source.cellBody),
    (``Psi2.Run.goodStep, ``Psi2.addEntry),
    (``Psi2.Run.goodStep, ``Psi2.passes)]
  for (parent,child) in edges do
    let info ← getConstInfo parent
    let some value := info.value? true | throwError m!"No proof/definition value {parent}"
    unless value.getUsedConstants.contains child do
      throwError m!"Missing direct proof/definition edge {parent} to {child}"
    logInfo m!"D30_DIRECT_SOURCE_MATH_COUPLING {parent} to {child}"
  logInfo "D30_DIRECT_COUPLING_NOT_MERELY_CONJUNCTION_PASS"
