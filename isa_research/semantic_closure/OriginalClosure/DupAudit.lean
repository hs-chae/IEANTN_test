import OriginalClosure.DupInventory
import OriginalClosure.ValueAudit

namespace OriginalClosure.Dup
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`OriginalClosure.Dup.source_mask,`OriginalClosure.Dup.geometry_eq,
    `OriginalClosure.Dup.families,`OriginalClosure.Dup.two_lanes,`OriginalClosure.Dup.packed_fields,
    `OriginalClosure.Dup.x64,`OriginalClosure.Dup.filled_double,`OriginalClosure.Dup.double_result,
    `OriginalClosure.Dup.old_alias_failure,`OriginalClosure.Dup.raw_site,`OriginalClosure.Dup.locations,
    `OriginalClosure.Dup.physical_site,`OriginalClosure.Dup.step_eq,`OriginalClosure.Dup.amendment,
    `OriginalClosure.Dup.polynomial]
  for name in roots do
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms in {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.Dup.polynomial
    [`OriginalClosure.Dup.amendment,`OriginalClosure.Dup.step_eq,`OriginalClosure.Dup.image,
     `OriginalClosure.Dup.same_action,`OriginalClosure.Dup.double_result,`OriginalClosure.Dup.packed_fields,
     `OriginalClosure.Dup.two_lanes,`OriginalClosure.Dup.geometry_eq,`OriginalClosure.Dup.parsed,
     `OriginalClosure.Dup.body_parsed,`OriginalClosure.Dup.x64,`OriginalClosure.Dup.filled_double,
     `OriginalClosure.Vector.range_eq,`OriginalClosure.Scalar.Raw.vector_polynomial] []
end OriginalClosure.Dup
