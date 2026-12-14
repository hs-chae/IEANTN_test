import LCMClosure.RoundingControls
import LCMClosure.DivisionCover
import ISAConsumer.Audit
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let div := `LCMClosure.UnsignedDivision
  let legacy := `LCMClosure.LegacyRounding
  let path := `LCMClosure.DivisionTrace
  for root in [legacy ++ `corrected_example,legacy ++ `wrong_helper,legacy ++ `down_negative_fraction,legacy ++ `down_exact_domain,legacy ++ `up_all,
      legacy ++ `guarded,legacy ++ `quotient_eq,div ++ `real_step,div ++ `fresh_decode,div ++ `inverse,div ++ `independent,
      div ++ `shared_source,div ++ `edge,div ++ `buffer,div ++ `quantitative,
      path ++ `each,path ++ `at_return,path ++ `cover,path ++ `historical_from_trace] do
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  ISAConsumer.Audit.requirePaths (div ++ `quantitative)
    [div ++ `buffer,div ++ `edge,div ++ `real_step,div ++ `produced,
     `BinaryLCM.ASL.Multiply.divide_source,`BinaryLCM.ASL.Multiply.divide_run,
     `BinaryLCM.ASL.Multiply.library_correct,`BinaryLCM.ASL.Multiply.ratio_iff,
     legacy ++ `quotient_eq,legacy ++ `guarded,legacy ++ `down_source,legacy ++ `up_source,
     `BinaryLCM.LanguageReference.Arithmetic.actualRules_eq,
     `HOLBridge.Division.fullStep,`LCMClosure.NativeStore.returned_arch,`BinaryLCM.quantitative_of_finite]
    [`LCMClosure.NativeStore.historical,`LCMSourcePV.prime_cover_checked]
  ISAConsumer.Audit.requirePaths (path ++ `historical_from_trace)
    [path ++ `cover,path ++ `at_return,path ++ `each,path ++ `Before.split,
     `LCMClosure.PrimeTrial.visit,`LCMClosure.PrimeTrial.each,`HOLBridge.Division.fullTrace,`HOLBridge.Division.unique_running,
     `FreshTransfer.original_machine_returns,`ISAConsumer.returned_cover,`BinaryLCM.quantitative_of_finite]
    [`LCMClosure.NativeStore.historical,`LCMClosure.quantitative,`LCMSourcePV.prime_cover_checked]
