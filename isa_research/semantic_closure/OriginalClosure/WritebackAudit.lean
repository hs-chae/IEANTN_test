import WritebackComparison
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let field := `HOLBridge.Writeback
  let row := `HOLBridge.Physical.WB
  let checks := ([`fields,`fixed,`complete,`counts,`decode_word,`fullStep,`fullTrace].map (field ++ ·)) ++
    ([`all_source_roots,`exact_original,`outcome_iff,`native_total,`comparison_iff,`original_comparison_iff,
      `raw_comparison_iff,`alias,`alias_event,`alias_pairs,`sp_zr,`matched_entries,`observations].map (row ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `raw_comparison_iff)
    (([`comparison_iff,`native_total,`all_source_roots,`outcome_iff,`exact_original].map (row ++ ·)) ++
     ([`complete,`fullStep,`decode_word].map (field ++ ·)) ++
     ([`postWstr_structure,`postWldr_structure,`postXstr_structure,`postXldr_structure,
       `preWstr_structure,`preWldr_structure,`preXstr_structure,`preXldr_structure].map (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (row ++ `alias) [row ++ `native_total,field ++ `fullStep,field ++ `decode_word] []
  ISAConsumer.Audit.requirePaths (row ++ `observations) [row ++ `native_total,field ++ `fullTrace] []
