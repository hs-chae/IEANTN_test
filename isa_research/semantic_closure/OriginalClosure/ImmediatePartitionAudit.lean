import ImmediateMemoryPartition
import ISAConsumer.Audit

open Lean Meta Elab Command

run_cmd liftTermElabM do
  let field := `HOLBridge.NarrowMemory
  let narrow := `HOLBridge.Physical.Narrow
  let outside := `HOLBridge.Physical.MemOutside
  let whole := `HOLBridge.Physical.ImmediatePartition
  let raw := `HOLBridge.MemoryOutside
  let family := `HOLBridge.Physical
  let checks :=
    ([`fields,`complete,`decode_word,`fullStep,`fullTrace].map (field ++ ·)) ++
    ([`all_source_roots,`matched_entries,`raw_comparison_iff,`observations].map (narrow ++ ·)) ++
    ([`fields,`complete,`decode_word].map (raw ++ ·)) ++
    ([`source_checked,`exact_original,`fullStep,`fullTrace,`prefetch_hint,`original_comparison_iff].map (outside ++ ·)) ++
    ([`field_bijection,`low_independent,`prefetch_on_outside,`counts,`split,`all_roots,
      `comparison,`fetched_comparison].map (whole ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  let structureNames := [`bnStore_structure,`bnLoad_structure,`bsW_structure,`bsX_structure,
    `hnStore_structure,`hnLoad_structure,`hsW_structure,`hsX_structure,
    `immWstr_structure,`immWldr_structure,`immXstr_structure,`immXldr_structure,`outsideMem_structure]
  ISAConsumer.Audit.requirePaths (whole ++ `fetched_comparison)
    ((structureNames.map (family ++ ·)) ++ ([`all_roots,`comparison,`split].map (whole ++ ·)) ++
     ([`native_total,`all_source_roots,`exact_original,`outcome_iff,`guard_iff].map (narrow ++ ·)) ++
     ([`complete,`decode_word,`fullStep].map (field ++ ·)) ++
     ([`complete,`decode_word].map (raw ++ ·)) ++ ([`exact_original,`fullStep].map (outside ++ ·))) []
  ISAConsumer.Audit.requirePaths (outside ++ `prefetch_hint)
    [outside ++ `fullTrace,outside ++ `fullStep,raw ++ `decode_word] []
