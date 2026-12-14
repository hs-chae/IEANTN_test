import OriginalClosure.ImmediateValues
import OriginalClosure.ValueAudit

namespace OriginalClosure.ImmediateFloat
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let roots := [`OriginalClosure.ImmediateFloat.source,`OriginalClosure.ImmediateFloat.formats,
    `OriginalClosure.ImmediateFloat.source_mask,`OriginalClosure.ImmediateFloat.class_mask,
    `OriginalClosure.ImmediateFloat.members,`OriginalClosure.ImmediateFloat.decode,`OriginalClosure.ImmediateFloat.packed_fields,
    `OriginalClosure.ImmediateFloat.all_double,`OriginalClosure.ImmediateFloat.unique,`OriginalClosure.ImmediateFloat.exact_value,
    `OriginalClosure.ImmediateFloat.sites,`OriginalClosure.ImmediateFloat.physical_double,`OriginalClosure.ImmediateFloat.instruction,
    `OriginalClosure.ImmediateFloat.same_tick,`OriginalClosure.ImmediateFloat.replaces,`OriginalClosure.ImmediateFloat.result]
  for name in roots do
    let axs ← collectAxioms name
    unless axs.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axioms in {name}: {axs}"
    let info ← getConstInfo name
    logInfo m!"CHECKED {name}: {info.type}\nAXIOMS {axs}"
  OriginalClosure.ValueAudit.requirePaths `OriginalClosure.ImmediateFloat.result
    [`OriginalClosure.ImmediateFloat.replaces,`OriginalClosure.ImmediateFloat.table,`OriginalClosure.ImmediateFloat.image,
     `OriginalClosure.ImmediateFloat.same_tick,`OriginalClosure.ImmediateFloat.instruction,`OriginalClosure.ImmediateFloat.packed_fields,
     `OriginalClosure.ImmediateFloat.all_double,`OriginalClosure.ImmediateFloat.source,`OriginalClosure.Scalar.writeZ_classification,
     `OriginalClosure.TinyWorkload.strict_return,`OriginalClosure.Scalar.Raw.strict_return] []
end OriginalClosure.ImmediateFloat
