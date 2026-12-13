import Lean
import Lean.Util.FoldConsts

/-! Rebind specified operations in an existing definition's kernel value.
Each rebuilt definition is checked. Each equality is congruence under the
actual enclosing term, followed by definitional equality. This tool supplies
neither an alternate source semantics nor a proof axiom. -/
namespace BinaryLCM.LanguageReference.Rebind
open Lean Meta Elab Command

structure Pair where
  value : Name
  eqProof : Name
  deriving Inhabited

abbrev Memo := NameMap (Option Pair)

private def owned (n : Name) : Bool :=
  let n := privateToUserName n
  (`BinaryLCM.ASL).isPrefixOf n || (`BinaryLCM.Reference).isPrefixOf n

private def replacement (term : Expr) (old : Name) (fresh : Expr) : Expr :=
  term.replace fun expression => if expression.isConstOf old then some fresh else none

private partial def walk (prefixName name : Name) (memo : Memo) : MetaM (Memo × Option Pair) := do
  if let some x := memo.find? name then return (memo,x)
  let pass := memo.insert name none
  unless owned name do return (pass,none)
  let .defnInfo ci ← getConstInfo name | return (pass,none)
  if ← isProp ci.type then return (pass,none)
  let mut map := pass
  let mut term := ci.value
  let mut proof ← mkEqRefl ci.value
  let mut used := false
  for child in ci.value.getUsedConstants do
    let (next,found) ← walk prefixName child map
    map := next
    if let some pair := found then
      let info ← getConstInfo child
      unless info.levelParams.isEmpty do throwError "unsupported universe at {child}"
      let (body,link) ← withLocalDeclD `operation info.type fun x => do
        let abs ← mkLambdaFVars #[x] (replacement term child x)
        let h ← mkCongrArg abs (← mkEqSymm (mkConst pair.eqProof))
        return (replacement term child (mkConst pair.value), h)
      proof ← mkEqTrans proof link
      term := body
      used := true
  unless used do return (map,none)
  let path := Name.str prefixName (toString name)
  let eqn := path ++ `corresponds
  let us := ci.levelParams.map Level.param
  try
    addDecl (.defnDecl { name := path, levelParams := ci.levelParams, type := ci.type, value := term,
                         hints := ci.hints, safety := .safe })
    let type ← mkEq (.const path us) (.const name us)
    addDecl (.thmDecl { name := eqn, levelParams := ci.levelParams, type, value := ← mkEqSymm proof })
  catch e =>
    throwError "cannot rebind {name} as {path}: {e.toMessageData}"
  let row : Pair := ⟨path,eqn⟩
  logInfo m!"rebuilt value {name} as {path}"
  return (map.insert name (some row),some row)

/-- Input triples are original symbol, independent replacement, and the checked
replacement-equals-original theorem. The output has the same type as the root. -/
def build (prefixName root : Name) (bindings : List (Name × Name × Name)) : MetaM Unit := do
  let mut map : Memo := {}
  for (k,v,h) in bindings do
    let expected ← mkEq (mkConst v) (mkConst k)
    unless ← isDefEq expected (← inferType (mkConst h)) do throwError "bad binding {k}: {h}"
    map := map.insert k (some ⟨v,h⟩)
  let (_,result) ← walk prefixName root map
  unless result.isSome do throwError "no replacements reached {root}"
end BinaryLCM.LanguageReference.Rebind
