import WritebackPartition
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let part := `HOLBridge.Physical.WritebackPartition
  let small := `HOLBridge.Physical.NWB
  let wide := `HOLBridge.Physical.WB
  let outside := `HOLBridge.Physical.WBOutside
  let checks := ([`counts,`field_bijection,`low_independent,`split,`all_roots,`comparison,`fetched_comparison].map (part ++ ·)) ++
    ([`alias,`alias_event,`matched_entries,`raw_comparison_iff,`observations].map (small ++ ·)) ++
    ([`fullStep,`fullTrace,`original_comparison_iff].map (outside ++ ·)) ++
    [`HOLBridge.NarrowWriteback.counts,`HOLBridge.WritebackOutside.counts]
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (part ++ `fetched_comparison)
    (([`split,`all_roots,`comparison].map (part ++ ·)) ++
      ([`all_source_roots,`exact_original,`outcome_iff].map (small ++ ·)) ++
      ([`all_source_roots,`exact_original,`outcome_iff].map (wide ++ ·)) ++
      [outside ++ `exact_original,outside ++ `fullStep,`HOLBridge.Physical.outsideWB_structure,
       `HOLBridge.WritebackOutside.complete,`HOLBridge.WritebackOutside.decode_word,
       `HOLBridge.Writeback.complete,`HOLBridge.Writeback.decode_word,
       `HOLBridge.NarrowWriteback.complete,`HOLBridge.NarrowWriteback.decode_word] ++
      ([`postBstore_structure,`postBload_structure,`postBsignedX_structure,`postBsignedW_structure,
        `postHstore_structure,`postHload_structure,`postHsignedX_structure,`postHsignedW_structure,
        `preBstore_structure,`preBload_structure,`preBsignedX_structure,`preBsignedW_structure,
        `preHstore_structure,`preHload_structure,`preHsignedX_structure,`preHsignedW_structure,
        `postWstr_structure,`postWldr_structure,`postXstr_structure,`postXldr_structure,
        `preWstr_structure,`preWldr_structure,`preXstr_structure,`preXldr_structure].map (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (small ++ `alias) [small ++ `native_total,`HOLBridge.NarrowWriteback.fullStep] []
  ISAConsumer.Audit.requirePaths (small ++ `observations) [small ++ `native_total,`HOLBridge.NarrowWriteback.fullTrace] []
  ISAConsumer.Audit.requirePaths (outside ++ `fullTrace) [`HOLBridge.WritebackOutside.decode_word] []
