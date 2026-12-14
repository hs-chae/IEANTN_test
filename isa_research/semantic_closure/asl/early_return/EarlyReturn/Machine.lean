import EarlyReturn.Consumer
import EarlyReturn.Offside
import Lean

namespace EarlyReturn.Image
open Lean Meta Elab Command

private abbrev Memo := NameMap (Option (Name × Name))

/-- Only paths which contain the checked return evaluator are reconstructed.
The equality attached to each replacement is submitted to the kernel. -/
private partial def rebuild (n : Name) (memo : Memo) : MetaM (Memo × Option (Name × Name)) := do
  if let some cached := memo.find? n then return (memo,cached)
  let mut done := memo.insert n none
  unless [`AslClosure,`BinaryLCM.ASL,`BinaryLCM.LanguageReference].any (·.isPrefixOf (privateToUserName n)) do return (done,none)
  let .defnInfo ci ← getConstInfo n | return (done,none)
  if ← isProp ci.type then return (done,none)
  let mut expr := ci.value
  let mut eqv ← mkEqRefl expr
  let mut different := false
  for child in ci.value.getUsedConstants do
    let (cache,res) ← rebuild child done
    done := cache
    if let some (newName,proof) := res then
      let old := mkConst child
      let change (arg : Expr) := expr.replace (fun t => if t == old then some arg else none)
      eqv ← withLocalDeclD `callee (← inferType old) (fun x => do
        let context ← mkLambdaFVars #[x] (change x)
        mkEqTrans eqv (← mkCongrArg context (← mkEqSymm (mkConst proof))))
      expr := change (mkConst newName)
      different := true
  unless different do return (done,none)
  unless ci.levelParams.isEmpty do throwError "unexpected polymorphic return consumer {n}"
  let fresh := Name.str `EarlyReturn.Image n.toString
  let justified := fresh ++ `agrees
  addDecl (.defnDecl {ci with name := fresh,value := expr})
  addDecl (.thmDecl {name := justified,levelParams := [],type := ← mkEq (mkConst fresh) (mkConst n),value := ← mkEqSymm eqv})
  let update := some (fresh,justified)
  return (done.insert n update,update)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 18000000 in
run_cmd liftTermElabM do
  let mem : Memo := ({} : Memo).insert ``AslClosure.Legacy.run (some (``Consumer.run,``Consumer.run_function))
  let mem := mem.insert ``BinaryLCM.ASL.Offside.Code.run (some (``Control.run,``Control.function_eq))
  let (map,some _) ← rebuild ``AslClosure.tick mem | throwError "no actual tick path into the return evaluator"
  logInfo m!"{(map.toList.filter (·.2.isSome)).length} source-machine definitions or substitutions"

end EarlyReturn.Image

namespace EarlyReturn
open BinaryLCM BinaryLCM.Reference

noncomputable def tick := Image.«AslClosure.tick»
theorem tick_eq : tick = AslClosure.tick := Image.«AslClosure.tick».agrees

theorem first_returns (s : State) (entry : ValidEntry s) :
    ∃ before after, Post tick s before ∧ Post tick (AslClosure.Ports.Pages.enter s) after ∧
      after.mem = AslClosure.Ports.Pages.withPages before.mem ∧ readback after = reference ∧ readback before = reference := by
  rw [tick_eq]
  exact AslClosure.Ports.Pages.first_returns s entry

end EarlyReturn
