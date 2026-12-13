import LCMClosure.Endpoint
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`LCMClosure.reference_edge, `LCMClosure.follow, `LCMClosure.represents_entry,
    `LCMClosure.reference_buffer, `LCMClosure.certified_execution, `LCMClosure.quantitative]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unapproved axioms for {root}: {axioms}"
    let decl ← getConstInfo root
    logInfo m!"CHECKED {root}: {decl.type}\nAXIOMS {axioms}"
  ISAConsumer.Audit.requirePaths `LCMClosure.quantitative
    [`LCMClosure.certified_execution,`LCMClosure.reference_buffer,`LCMClosure.follow,
     `LCMClosure.reference_edge,`LCMClosure.Store.primecover_store,
     `LCMClosure.Store.raw_project_iff,`LCMClosure.Store.native_decode,`LCMClosure.Store.independent_decode,
     `FreshTransfer.agree_at,`FreshA64.Application.machine_returns,
     `FreshA64.decode,`FreshA64.eval,`FreshA64.Application.checked_rows,
     `AslClosure.tick_eq,`AslClosure.tick,`AslClosure.add64_eq,`AslClosure.or64_eq,
     `BinaryLCM.LanguageReference.tick,`BinaryLCM.ASL.xml_decode_parameters,
     `BinaryLCM.ASL.CoreLanguage.sites_agree,`BinaryLCM.Reference.readback,
     `BinaryLCM.covered_of_returned,`BinaryLCM.quantitative_of_finite]
    [`BinaryLCM.producer_correct,`BinaryLCM.realized_cover,`BinaryLCM.finite_from_binary,
     `BinaryLCM.quantitative,`ISAConsumer.quantitative_positive,`BinaryLCM.Reference.producer_correct,
     `BinaryLCM.LanguageReference.producer_correct,`BinaryLCM.LanguageReference.execution_and_quantitative,
     `LCMSourcePV.PrimeCover.Math.run,`sorryAx]
