/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import D30RestrictedSourceConsumer
import Lean
open Lean in
run_cmd do
  let roots := #[``RHFrontier.D30.SourceState.psi_0712121,
    ``RHFrontier.D30.SourceState.endpoints_of_source,
    ``RHFrontier.D30.SourceState.source_enclosure,
    ``RHFrontier.D30.Initialized.actual_projection,
    ``RHFrontier.D30.Initialized.values_eq,
    ``RHFrontier.D30.Initialized.source_trace]
  for root in roots do
    let axioms ← Lean.collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError m!"Unapproved source-state axiom {root} = {axioms}"
    logInfo m!"D30_RESTRICTED_SOURCE_AXIOMS {root} = {axioms}"
  let edges := #[( ``RHFrontier.D30.SourceState.psi_0712121, ``RHFrontier.D30.Initialized.actual_projection),
    (``RHFrontier.D30.SourceState.psi_0712121, ``RHFrontier.D30.SourceState.endpoints_of_source),
    (``RHFrontier.D30.SourceState.psi_0712121, ``RHFrontier.D30.Initialized.values_eq),
    (``RHFrontier.D30.SourceState.psi_0712121, ``RHFrontier.D30.Postprocess.all_cells),
    (``RHFrontier.D30.SourceState.endpoints_of_source, ``RHFrontier.D30.SourceState.source_enclosure),
    (``RHFrontier.D30.SourceState.source_enclosure, ``RHFrontier.D30.Initialized.values_eq),
    (``RHFrontier.D30.Initialized.values_eq, ``RHFrontier.D30.Initialized.to_loop),
    (``RHFrontier.D30.Initialized.to_loop, ``RHFrontier.D30.Initialized.prefix_eq_loop),
    (``RHFrontier.D30.Initialized.prefix_eq_loop, ``RHFrontier.D30.State.source_initialization),
    (``RHFrontier.D30.Initialized.actual_projection, ``RHFrontier.D30.State.actual_source_projection),
    (``RHFrontier.D30.State.actual_source_projection, ``RHFrontier.D30.State.all_source_cells),
    (``RHFrontier.D30.State.projection_values, ``Psi2.Run.chunk_spec),
    (``Psi2.Run.goodStep, ``Psi2.Run.expr),
    (``Psi2.Run.goodStep, ``Psi2.Run.stmt)]
  for (parent,child) in edges do
    let info ← getConstInfo parent
    let some value := info.value? true | throwError m!"No value {parent}"
    unless value.getUsedConstants.contains child do
      throwError m!"Missing direct source-word data edge {parent} to {child}"
    logInfo m!"D30_RESTRICTED_SOURCE_EDGE {parent} to {child}"
  logInfo "D30_RESTRICTED_SOURCE_WORD_POSTCONDITION_PASS roots6 edges14 no-native no-sorry"
