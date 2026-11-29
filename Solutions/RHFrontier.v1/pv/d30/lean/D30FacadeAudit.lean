/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier independent verification
-/
import D30SourceFinal
import Lean
open Lean in
run_cmd do
  for root in #[``RHFrontier.D30.Source.source_correspondence,
    ``RHFrontier.D30.Source.main_output, ``RHFrontier.D30.Source.psi_08032351] do
    let axioms ← Lean.collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError m!"D30 facade unapproved axiom {root} = {axioms}"
    let info ← getConstInfo root
    match info with
    | .thmInfo value =>
      unless value.value.getUsedConstants.contains ``Psi2.Verified.actual_source_and_bound do
        throwError m!"D30 facade does not consume actual source provider {root}"
    | _ => throwError "D30 facade is not a theorem"
    logInfo m!"D30_FACADE_SOURCE_ROOT {root} = {axioms}"
  logInfo "D30_FACADE_3_SOURCE_EDGES_STD3_PASS"
