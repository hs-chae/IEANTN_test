import OriginalClosure.FloatingApplications
import OriginalClosure.ValueAudit

namespace OriginalClosure.FloatingAbsence
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let row := `OriginalClosure.FloatingAbsence
  for name in [`exact_original,`no_shared_step,`complete,`words,`full_form,`exclusive,`in_union,
      `union_card,`counts,`raw_word_count,`strict_prefix,`strict_separation,`vector_separation] do
    let root := row ++ name
    let axs ← collectAxioms root
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom in {root}: {axs}"
    let info ← getConstInfo root
    logInfo m!"CHECKED {root}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths (row ++ `full_form)
    (([`words,`complete,`fetched,`exact_original].map (row ++ ·)) ++
     ([`scalarAdd_structure,`scalarSub_structure,`scalarMul_structure,`scalarDiv_structure,
       `vectorAdd_structure,`halfAdd_structure,`vectorMul_structure,`halfMul_structure,
       `immediate_structure,`signalingCompare_structure].map (`HOLBridge.Physical ++ ·))) []
  OriginalClosure.ValueAudit.requirePaths (row ++ `raw_word_count)
    [row ++ `union_card,row ++ `disjoint_cubes,row ++ `exclusive,`OriginalClosure.MaskCardinality.card] []
  OriginalClosure.ValueAudit.requirePaths (row ++ `strict_separation)
    [row ++ `strict_prefix,row ++ `fetched,`OriginalClosure.NormalAddMachine.preserves,`FreshFP.Strict.checkedDecode] []
  OriginalClosure.ValueAudit.requirePaths (row ++ `vector_separation)
    [`OriginalClosure.NormalVectorMachine.keep,`OriginalClosure.TinyWorkload.vector_repaired,row ++ `fetched] []
end OriginalClosure.FloatingAbsence
