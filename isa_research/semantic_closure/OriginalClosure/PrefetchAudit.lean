import PrefetchAddress
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let f := `HOLBridge.Prefetch
  let c := `HOLBridge.Physical.PrefetchRow
  let checks := ([`complete,`fields,`counts,`decode_word].map (f ++ ·)) ++
    ([`exact_original,`source_checked,`fetched,`fullStep,`fullTrace,`comparison,`fetched_comparison,
      `all_addresses,`addresses_distinct].map (c ++ ·))
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms for {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (c ++ `fetched_comparison)
    (([`comparison,`fullStep,`fetched,`source_checked,`guard_iff,`exact_original].map (c ++ ·)) ++
      [f ++ `decode_word,`HOLBridge.Physical.prfmReg_structure,`HOLBridge.Physical.prfum_structure]) []
  ISAConsumer.Audit.requirePaths (c ++ `all_addresses)
    (([`fullTrace,`fullStep,`exact_original,`address_image].map (c ++ ·)) ++ [f ++ `decode_word]) []
