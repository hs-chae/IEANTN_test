import EarlyReturn.Rebuild
import EarlyReturn.Applications.Unpack
import EarlyReturn.Applications.Folded
import OriginalClosure.NormalAddMachine
import OriginalClosure.NormalVectorMachine
import OriginalClosure.TinyWorkload

namespace EarlyReturn.Applications.Image
open Lean Meta Elab Command EarlyReturn.Rebuild
set_option maxRecDepth 131072
set_option maxHeartbeats 28000000

/-- Transfer the already-checked original execution theorem across the checked
 replacement of a transition in its conclusion, preserving every quantifier and
 numerical or state observation in that conclusion. -/
private def liftResult (old root fresh : Name) : MetaM Unit := do
  let before ← getConstInfo old
  let newRoot := Name.str `EarlyReturn.Applications.Image root.toString
  let eq ← mkEqSymm (mkConst (newRoot ++ `agrees))
  let k := mkConst root
  let (conclusion,equality) ← withLocalDeclD `transition (← inferType k) fun v => do
    let body := before.type.replace (fun t => if t == k then some v else none)
    unless body != before.type do throwError "{old} does not mention {root}"
    let context ← mkLambdaFVars #[v] body
    return (body.replaceFVar v (mkConst newRoot),← mkCongrArg context eq)
  addDecl (.thmDecl {name:=fresh,levelParams:=[],type:=conclusion,value:=← mkEqMP equality (mkConst old)})

run_cmd liftTermElabM do
  let mut map : Memo := ({} : Memo).insert ``SemanticFP.UnpackSource.callWrapper (some (``Unpack.wrapper,``Unpack.wrapper_eq))
  map := map.insert ``SemanticFP.UnpackSource.execute (some (``Unpack.execute,``Unpack.execute_eq))
  map := map.insert ``FreshFP.xread (some (``Folded.port,``Folded.port_eq))
  let allowed := [`OriginalClosure,`SemanticFP,`FreshFP,`ExactTiny,`FFTCore,`Strict]
  for (root,old,result) in [(``OriginalClosure.NormalAddMachine.step,``OriginalClosure.NormalAddMachine.strict_return,`EarlyReturn.Applications.strict_nu),
      (``OriginalClosure.NormalVectorMachine.step,``OriginalClosure.NormalVectorMachine.polynomial,`EarlyReturn.Applications.vector_fftw),
      (``OriginalClosure.TinyWorkload.process,``OriginalClosure.TinyWorkload.scalar_result,`EarlyReturn.Applications.scalar_fftw),
      (``FreshFP.nuExecution,``FreshFP.nuReturned,`EarlyReturn.Applications.folded_nu),
      (``FreshFP.finished,``FreshFP.fftwReturned,`EarlyReturn.Applications.folded_fftw)] do
    let (memo,some _) ← rebuild `EarlyReturn.Applications.Image allowed root map | throwError "no source-return path in {root}"
    map := memo
    liftResult old root result
  logInfo m!"{(map.toList.filter (·.2.isSome)).length} source-machine definitions or substitutions across five FP callers"

end EarlyReturn.Applications.Image
