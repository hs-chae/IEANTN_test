import ImmMemoryComparison
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let bridge := `HOLBridge.Physical.ImmMemory
  let decoder := `HOLBridge.ImmediateMemory
  for root in ([`complete,`fields,`count,`decode_word,`fullStep,`fullTrace].map (decoder ++ ·)) ++
      ([`all_source_roots,`native_total,`matched_entries,`original_comparison_iff,`raw_comparison_iff,
        `observations].map (bridge ++ ·)) do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (bridge ++ `raw_comparison_iff)
    (([`complete,`decode_word,`fullStep].map (decoder ++ ·)) ++
     ([`native_total,`all_source_roots,`exact_original,`outcome_iff,`guard_iff].map (bridge ++ ·)) ++
     ([`immWstr_structure,`immWldr_structure,`immXstr_structure,`immXldr_structure].map (`HOLBridge.Physical ++ ·))) []
