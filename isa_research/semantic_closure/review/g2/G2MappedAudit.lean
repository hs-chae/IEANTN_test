import G2Audit
import AslClosure.StageMapped
import OriginalClosure.ValueAudit

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let root := `G2Review.source_fetch
  OriginalClosure.ValueAudit.requirePaths root [`AslClosure.Ports.Stage.Mapped.descriptor,
    `AslClosure.Ports.Stage.Mapped.descriptor_eq,`AslClosure.Ports.Stage.Mapped.covered,
    `AslClosure.Ports.Stage.Caller.run,`AslClosure.Ports.Stage.descriptor] []
