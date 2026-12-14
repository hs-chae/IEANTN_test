import OriginalClosure.MultiplyPartition
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let out := `OriginalClosure.MultiplyOutside
  let parent := `OriginalClosure.MultiplyPartition
  for n in [out ++ `reconstruct,out ++ `classify,out ++ `raw_parts,out ++ `decode_outside,out ++ `raw_counts,
      out ++ `word_value,out ++ `execution,out ++ `fetch,out ++ `fullStep,out ++ `fullTrace,out ++ `empty_iff,
      parent ++ `shared_image,parent ++ `outside_iff,parent ++ `whole] do
    let axs ← collectAxioms n
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "unexpected axioms {n}: {axs}"
    let info ← getConstInfo n
    logInfo m!"CHECKED {n}: {info.type}\nAXIOMS {axs}"
