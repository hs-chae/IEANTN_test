import UnscaledEntries
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let row := `HOLBridge.Physical.UnscaledRow
  let fields := `HOLBridge.Unscaled
  let checks := ([`counts,`independent,`outside_word,`all_roots,`comparison,`fetched_comparison,`original_outside,
      `same_register,`prefetch_event,`matched_entries,`observations].map (row ++ ·)) ++
    ([`fields,`complete,`prefetch,`decode_word,`fullStep,`fullTrace].map (fields ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `fetched_comparison)
    (([`all_roots,`exact_original,`outside_iff,`native_total,`outcome_iff,`original_outside,`original_shared].map (row ++ ·)) ++
     ([`complete,`decode_word,`fullStep].map (fields ++ ·)) ++
     ([`uBstore_structure,`uBload_structure,`uBsignedX_structure,`uBsignedW_structure,
       `uHstore_structure,`uHload_structure,`uHsignedX_structure,`uHsignedW_structure,
       `uWstore_structure,`uWload_structure,`uXstore_structure,`uXload_structure,`outsideUnscaled_structure].map
       (`HOLBridge.Physical ++ ·))) []
  ISAConsumer.Audit.requirePaths (row ++ `observations) [row ++ `native_total,fields ++ `fullTrace] []
  ISAConsumer.Audit.requirePaths (row ++ `prefetch_event) [fields ++ `prefetch,fields ++ `fullStep,fields ++ `fullTrace] []
