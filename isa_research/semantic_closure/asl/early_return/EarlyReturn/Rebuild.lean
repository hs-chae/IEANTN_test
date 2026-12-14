import Lean
namespace EarlyReturn.Rebuild
open Lean Meta

theorem transported {α : Sort u} {β : α → Sort v} (f : (a : α) → β a) {a b : α} (h : a = b) :
    cast (congrArg β h) (f a) = f b := by cases h; rfl

abbrev Memo := NameMap (Option (Name × Name))

/-- Only paths which contain the checked return evaluator are reconstructed.
The equality attached to each replacement is submitted to the kernel. -/
partial def rebuild (prefixName : Name) (allowed : List Name) (n : Name) (memo : Memo) : MetaM (Memo × Option (Name × Name)) := do
  if let some cached := memo.find? n then return (memo,cached)
  let mut done := memo.insert n none
  unless allowed.any (·.isPrefixOf (privateToUserName n)) do return (done,none)
  let .defnInfo ci ← getConstInfo n | return (done,none)
  if ← isProp ci.type then return (done,none)
  -- Preserve the predicates against which existing Decidable witnesses were
  -- checked. The witnesses themselves can still consume the rebuilt evaluator.
  if ← forallTelescopeReducing ci.type (fun _ result => pure result.isProp) then return (done,none)
  let mut expr := ci.value
  let mut eqv ← mkEqRefl expr
  let mut different := false
  for child in ci.value.getUsedConstants do
    let (cache,res) ← rebuild prefixName allowed child done
    done := cache
    if let some (newName,proof) := res then
      let old := mkConst child
      let change (arg : Expr) := expr.replace (fun t => if t == old then some arg else none)
      let (changed,nextProof) ← withLocalDeclD `callee (← inferType old) fun x => do
        let context ← mkLambdaFVars #[x] (change x)
        let equality := mkConst proof
        let contextType ← whnf (← inferType context)
        if contextType.bindingBody!.hasLooseBVar 0 then
          let h ← mkAppM ``transported #[context,equality]
          let (some (_,lhs,_)) := (← inferType h).eq? | throwError "dependent replacement at {n}"
          return (lhs,← mkEqTrans eqv (← mkEqSymm h))
        else
          return (change (mkConst newName),← mkEqTrans eqv (← mkCongrArg context (← mkEqSymm equality)))
      expr := changed
      eqv := nextProof
      different := true
  unless different do return (done,none)
  unless ci.levelParams.isEmpty do throwError "unexpected polymorphic return consumer {n}"
  let fresh := Name.str prefixName n.toString
  let justified := fresh ++ `agrees
  addDecl (.defnDecl {ci with name := fresh,value := expr})
  addDecl (.thmDecl {name := justified,levelParams := [],type := ← mkEq (mkConst fresh) (mkConst n),value := ← mkEqSymm eqv})
  let update := some (fresh,justified)
  return (done.insert n update,update)

end EarlyReturn.Rebuild
