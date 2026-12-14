import LiteralMemoryDataTrace
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let field := `HOLBridge.LiteralMemory
  let row := `HOLBridge.Physical.LiteralRow
  let checks := ([`fields,`fixed,`complete,`count,`decode_word].map (field ++ ·)) ++
    ([`exact_original,`source_checked,`fullStep,`fullTrace,`comparison,`fetched_comparison,`discards,
      `dit_addressing].map (row ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (row ++ `fetched_comparison)
    (([`comparison,`fullStep,`source_checked,`exact_original,`guard_iff].map (row ++ ·)) ++
      [field ++ `complete,field ++ `decode_word,`HOLBridge.Physical.literalMem_structure]) []
  ISAConsumer.Audit.requirePaths (row ++ `dit_addressing)
    (([`discards,`fullTrace,`fullStep].map (row ++ ·)) ++
     [`HOLBridge.Physical.RegMemory.DataTrace.discarded_load,`HOLBridge.Physical.RegMemory.DataTrace.word_value]) []
