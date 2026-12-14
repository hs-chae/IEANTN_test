import LCMClosure.DivisionHandoff
import ISAConsumer.Audit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let q := `LCMClosure.ArchitecturalEq
  let a := `LCMClosure.PhysicalDivision
  let d := `LCMClosure.CheckedDivision
  for root in ([`decoded_reads,`step,`run,`private_injective,`all_private_runs].map (q ++ ·)) ++
      ([`both_iff,`full].map (d ++ ·)) ++
      ([`actual_words,`original,`exact_original,`three,`at_trial,`each_trial].map (a ++ ·)) do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms in {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (q ++ `all_private_runs)
    [q ++ `run,q ++ `step,q ++ `decoded_reads,`FreshA64.eval_congr_regs] []
  ISAConsumer.Audit.requirePaths (a ++ `three)
    [a ++ `exact_original,`HOLBridge.Physical.xudiv_structure,a ++ `bytes,a ++ `original,
     d ++ `full,`HOLBridge.Division.fullStep,`LCMClosure.UnsignedDivision.fresh_decode,
     q ++ `executed] []
  ISAConsumer.Audit.requirePaths (a ++ `each_trial)
    [a ++ `at_trial,a ++ `exact_original,`HOLBridge.Physical.xudiv_structure,
     `LCMClosure.TrialArithmetic.same_trace,`LCMClosure.UnsignedDivision.produced,
     d ++ `full,q ++ `decoded_reads] []
