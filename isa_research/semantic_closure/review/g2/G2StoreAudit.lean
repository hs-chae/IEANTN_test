import G2StoreControl
import OriginalClosure.ValueAudit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let check (root : Name) (required : List Name) (forbidden : List Name := []) := do
    OriginalClosure.ValueAudit.requirePaths root required forbidden
    let axs ← Lean.collectAxioms root
    unless axs.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    logInfo m!"AXIOMS {root} {axs}"
  check `G2Review.write_total [`BinaryLCM.ASL.Platform.memWrite_parsed,
    `BinaryLCM.ASL.Platform.memSingleWrite_parsed,`BinaryLCM.ASL.Platform.translated_eq,
    `BinaryLCM.ASL.Platform.checkAlignment8_eq,`BinaryLCM.ASL.Platform.alignmentFromSource_eq,
    `BinaryLCM.ASL.Platform.bigEndian_eq,`BinaryLCM.ASL.Platform.memWrite_eq]
  check `G2Review.source_write_total [`AslClosure.memoryWrite_original,`AslClosure.Ports.writeBytes,
    `AslClosure.Ports.Tables.walk,`G2Review.write_total]
  check `G2Review.str_failure [`BinaryLCM.ASL.Platform.readRegister64_eq,`BinaryLCM.ASL.Platform.extendReg_ux3,
    `BinaryLCM.ASL.Platform.str_parsed]
  check `G2Review.fetched_store [`G2Review.source_tick,`G2Review.str_failure,`G2Review.write_total,
    `BinaryLCM.ASL.xml_decode_parameters,`BinaryLCM.ASL.XMLChecks.all_sites,`BinaryLCM.Reference.executeWord_at,
    `BinaryLCM.ASL.Platform.str_34] [`BinaryLCM.ASL.Platform.exec_34_project]
  check `G2Review.checked_store [`G2Review.fetched_store,`LCMClosure.Store.checked_step,
    `LCMClosure.Store.independent_decode,`LCMClosure.Store.primecover_store,`LCMClosure.Store.raw_project_iff,
    `LCMClosure.ArchitecturalEq.executed] [`LCMClosure.reference_edge]
  check `G2Review.all_sites [`G2Review.checked_store,`G2Review.nonstore_edges,
    `G2Review.xml_execution,`G2Review.fetched_store] [`LCMClosure.reference_edge]
  check `G2Review.unaligned_witness [`G2Review.relaxed_difference,`G2Review.checked_store,
    `LCMClosure.Store.checked_step,`LCMClosure.executable_range,`LCMClosure.store_guard]
  check `G2Review.no_fault_classifier [`G2Review.every_denied_byte,`G2Review.only_alignment_fails,`G2Review.source_tick]
