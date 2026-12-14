import G2Application
import G2Controls
import G2Count
import OriginalClosure.ValueAudit

open Lean Meta Elab Command

run_cmd liftTermElabM do
  let check (root : Name) (required : List Name) (forbidden : List Name := []) := do
    OriginalClosure.ValueAudit.requirePaths root required forbidden
    let axs ← Lean.collectAxioms root
    unless axs.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    logInfo m!"AXIOMS {root} {axs}"
  check `G2Review.source_fetch [`AslClosure.memoryFetch_original,`BinaryLCM.ASL.Platform.translated_eq,
    `BinaryLCM.ASL.Platform.alignmentFromSource_eq,`BinaryLCM.ASL.Platform.memSingleRead_parsed,
    `AslClosure.Ports.Tables.inspect,`AslClosure.Ports.Tables.walk,`AslClosure.Ports.readBytes]
  check `G2Review.source_tick [`AslClosure.tick_eq,`BinaryLCM.Reference.tick_unfold,`G2Review.source_fetch]
  check `G2Review.xml_execution [`BinaryLCM.ASL.xml_decode_parameters,`BinaryLCM.ASL.XMLChecks.all_sites,
    `BinaryLCM.Reference.executeWord_at,`BinaryLCM.Reference.dispatch_mul,`BinaryLCM.ASL.CoreLanguage.sites_agree,
    `BinaryLCM.ASL.Platform.exec_40_project]
  check `G2Review.nonstore_edges [`G2Review.xml_execution,`G2Review.source_tick,`G2Review.projected_fetch,
    `FreshTransfer.decodes,`FreshTransfer.agree_at,`LCMClosure.ArchitecturalEq.executed,`LCMClosure.executable_range]
    [`LCMClosure.reference_edge,`LCMClosure.UnsignedDivision.edge]
  check `G2Review.exact_division [`G2Review.source_dispatch,`LCMClosure.UnsignedDivision.mask,
    `HOLBridge.Division.raw_fields,`LCMClosure.CheckedDivision.step,`LCMClosure.UnsignedDivision.fresh_decode,
    `LCMClosure.UnsignedDivision.produced,`LCMClosure.LegacyRounding.guarded,`BinaryLCM.ASL.Multiply.divide_source,
    `BinaryLCM.ASL.Multiply.divide_run,`BinaryLCM.ASL.Platform.readRegister64_eq]
    [`LCMClosure.UnsignedDivision.legacyTick,`G2Review.high_control]
  check `G2Review.high_control [`G2Review.repair_iff,`LCMClosure.UnsignedDivision.legacyTick,
    `G2Review.source_tick,`LCMClosure.UnsignedDivision.source_value]
  check `G2Review.zero_divisor [`G2Review.source_dispatch,`LCMClosure.UnsignedDivision.source_value]
  check `G2Review.both_sources [`G2Review.source_dispatch,`G2Review.xml_execution,`HOLBridge.Division.execution,
    `LCMClosure.UnsignedDivision.produced,`G2Review.source_tick]
  check `G2Review.actual_trial [`G2Review.exact_division,`G2Review.view_fetch_permission,`BinaryLCM.ASL.Platform.sitePlatform]
  check `G2Review.historical [`G2Review.returned_buffer,`G2Review.repaired_edge,`LCMClosure.UnsignedDivision.edge,`AslClosure.memoryFetch_original,
    `LCMClosure.follow_edges,`LCMClosure.certify_buffer,`LCMClosure.quantitative_from_result]
    [`LCMClosure.UnsignedDivision.quantitative,`LCMClosure.UnsignedDivision.buffer,`LCMClosure.quantitative]
  check `G2Review.realized_count [`G2Review.discrepancy_count,`G2Review.realized_discrepancy,`G2Review.discrepancy_iff,
    `G2Review.install_word,`G2Review.indexed_disagreement,`G2Review.repair_iff,`LCMClosure.UnsignedDivision.source_value]
  check `G2Review.every_denied_byte [`G2Review.source_tick,`G2Review.source_dispatch]
  check `G2Review.final_aligned_word [`G2Review.zero_divisor,`G2Review.division_value]
  check `G2Review.only_alignment_fails [`G2Review.source_tick,`G2Review.source_dispatch]
