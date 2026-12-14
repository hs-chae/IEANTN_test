import AslClosure.Published
import AslClosure.Procedures
import AslClosure.Endian
import AslClosure.MemoryPorts
import AslClosure.StageMapped
import ASLLang.Machine

namespace AslClosure
open Lean Meta Elab Command BinaryLCM

-- Closed operators of the same width as the Core and ORR services.
noncomputable def add64 := @DDI.binary 64 .add
noncomputable def and64 := @DDI.binary 64 .band
noncomputable def or64 := @DDI.binary 64 .bor
noncomputable def xor64 := @DDI.binary 64 .bxor
noncomputable def not64 := @DDI.unary 64

theorem add64_eq : add64 = (· + ·) := funext fun x => funext fun y =>
  (DDI.binary_legacy .add x y).trans (binary_implements .add x y)
theorem and64_eq : and64 = (· &&& ·) := funext fun x => funext fun y =>
  (DDI.binary_legacy .band x y).trans (binary_implements .band x y)
theorem or64_eq : or64 = (· ||| ·) := funext fun x => funext fun y =>
  (DDI.binary_legacy .bor x y).trans (binary_implements .bor x y)
theorem xor64_eq : xor64 = (· ^^^ ·) := funext fun x => funext fun y =>
  (DDI.binary_legacy .bxor x y).trans (binary_implements .bxor x y)
theorem not64_eq : not64 = (~~~·) := funext fun x => (DDI.unary_legacy x).trans (unary_implements x)

namespace Rewrite

/-- Replace a closed subterm in a kernel value and extend its congruence proof. -/
private def substitute (value proof old fresh same : Expr) : MetaM (Expr × Expr) := do
  let replaceBy (t : Expr) := value.replace fun e => if e == old then some t else none
  withLocalDeclD `operator (← inferType old) fun x => do
    let context ← mkLambdaFVars #[x] (replaceBy x)
    let eqv ← mkCongrArg context (← mkEqSymm same)
    return (replaceBy fresh, ← mkEqTrans proof eqv)

/-- Only primitive applications inside the two independently inventoried ASL evaluators are
eligible. Every substitution uses a kernel theorem at the actual inferred monomorphic type. -/
private def substOps (n : Name) (v : Expr) : MetaM (Expr × Expr × Bool) := do
  let mut value := v
  let mut eqv ← mkEqRefl v
  let mut changed := false
  let publicName := privateToUserName n
  if publicName == `BinaryLCM.ASL.Platform.alignService then
    let same := mkConst ``Ports.alignment_eq
    let some (_,_,old) := (← inferType same).eq? | throwError "expected alignment equality"
    unless (value.find? (· == old)).isSome do throwError "SCTLR[].A source operand missing"
    let (v',h') ← substitute value eqv old (mkConst ``Ports.alignment) same
    logInfo m!"source register: {publicName} -> AslClosure.Ports.alignment"
    return (v',h',true)
  let core := `BinaryLCM.ASL.CoreLanguage.Expr.eval
  let orr := `BinaryLCM.LanguageReference.Orr.effect
  unless core.isPrefixOf (privateToUserName n) || privateToUserName n == orr do
    return (value,eqv,false)
  for (op,arity,implementation,justification) in
    [(``HAdd.hAdd,4,``add64,``add64_eq),(``HAnd.hAnd,4,``and64,``and64_eq),
     (``HOr.hOr,4,``or64,``or64_eq),(``HXor.hXor,4,``xor64,``xor64_eq),
     (``Complement.complement,2,``not64,``not64_eq)] do
    let candidates ← IO.mkRef (#[] : Array Expr)
    value.forEach' fun e => do
      if e.getAppFn.isConstOf op && e.getAppNumArgs == arity && !e.hasLooseBVars then
        candidates.modify (·.push e)
      return true
    for e in (← candidates.get) do
      if !(value.find? (· == e)).isSome then continue
      let same := mkConst justification
      let some (_,_,rhs) := (← inferType same).eq? | throwError "expected operator equality"
      unless ← isDefEq e rhs do continue
      let (v',h') ← substitute value eqv e (mkConst implementation) same
      value := v'; eqv := h'; changed := true
      logInfo m!"source operator: {privateToUserName n} -> {implementation}"
  return (value,eqv,changed)

private abbrev Memo := NameMap (Option (Name × Name))

private def owned (n : Name) : Bool :=
  [`BinaryLCM.ASL,`BinaryLCM.Reference,`BinaryLCM.LanguageReference].any
    (·.isPrefixOf (privateToUserName n))

private partial def rebuild (name : Name) (memo : Memo) : MetaM (Memo × Option (Name × Name)) := do
  if let some p := memo.find? name then return (memo,p)
  let mut map := memo.insert name none
  unless owned name do return (map,none)
  let .defnInfo ci ← getConstInfo name | return (map,none)
  if ← isProp ci.type then return (map,none)
  let (v₀,h₀,c₀) ← substOps name ci.value
  let mut value := v₀
  let mut eqv := h₀
  let mut changed := c₀
  for child in ci.value.getUsedConstants do
    let (next,result) ← rebuild child map
    map := next
    if let some (fresh,same) := result then
      let (v',h') ← substitute value eqv (mkConst child) (mkConst fresh) (mkConst same)
      value := v'; eqv := h'; changed := true
  unless changed do return (map,none)
  unless ci.levelParams.isEmpty do throwError "polymorphic replacement unsupported at {name}"
  let target := Name.str `AslClosure.Image name.toString
  let equality := target ++ `corresponds
  addDecl (.defnDecl {ci with name := target, value})
  addDecl (.thmDecl {
    name := equality, levelParams := [], type := ← mkEq (mkConst target) (mkConst name)
    value := ← mkEqSymm eqv })
  let result := (target,equality)
  return (map.insert name (some result),some result)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
run_cmd liftTermElabM do
  let prior := `BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.StaticHelpers.sourceCall»
  let links : Memo := ({} : Memo).insert prior (some (``Legacy.sourceCalls,``Legacy.sourceCalls_equal))
  let links := links.insert ``LanguageReference.condition (some (``Legacy.Condition.sourced,``Legacy.Condition.sourced_equal))
  let endian := `BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.bigEndian»
  let links := links.insert endian (some (``Legacy.Endian.sourced,``Legacy.Endian.sourced_equal))
  let links := links.insert ``ASL.Platform.stage1 (some (``Ports.Stage.Mapped.descriptor,``Ports.Stage.Mapped.descriptor_eq))
  let links := links.insert ``Reference.Memory.fetch32 (some (``Ports.fetch32,``Ports.fetch32_eq))
  let links := links.insert ``Reference.Memory.write64 (some (``Ports.write64,``Ports.write64_eq))
  let (_,some _) ← rebuild `BinaryLCM.LanguageReference.tick links | throwError "no replacements"

end Rewrite

/-- Extensional agreement of the complete recursive expression evaluator over every frame,
including nested operations and leaf-service failure. -/
theorem expression_equal :
    Image.«BinaryLCM.ASL.CoreLanguage.Expr.eval» = ASL.CoreLanguage.Expr.eval :=
  Image.«BinaryLCM.ASL.CoreLanguage.Expr.eval».corresponds

/-- Equality of the entire scoped ORR block interface, including its partial loads and writes. -/
theorem orr_interface_equal :
    Image.«BinaryLCM.LanguageReference.Orr.semantics» = LanguageReference.Orr.semantics :=
  Image.«BinaryLCM.LanguageReference.Orr.semantics».corresponds

noncomputable def tick := Image.«BinaryLCM.LanguageReference.tick»

theorem tick_eq : tick = BinaryLCM.LanguageReference.tick :=
  Image.«BinaryLCM.LanguageReference.tick».corresponds

private def memoryName := Name.str `AslClosure.Image
  (`BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.memWrite»).toString

open Lean.Elab.Tactic in
noncomputable def memoryWrite : Reference.Memory → Reference.Address → BitVec 64 → Option Reference.Memory := by
  run_tac (← getMainGoal).assign (mkConst memoryName)

open Lean.Elab.Tactic in
theorem memoryWrite_original : memoryWrite = ASL.Platform.memWrite := by
  apply Eq.trans (b := LanguageReference.Image.«BinaryLCM.ASL.Platform.memWrite»)
  · run_tac (← getMainGoal).assign (mkConst (memoryName ++ `corresponds))
  · exact LanguageReference.Image.«BinaryLCM.ASL.Platform.memWrite».corresponds

/-- The actual rebuilt store service at site 34, over every address, memory and word
satisfying its existing alignment, physical range and write-access conditions. -/
theorem store_aligned (m : Reference.Memory) (a : Reference.Address) (v : BitVec 64)
    (ha : ASL.Platform.aligned a 8 = true) (hp : ASL.Platform.fitsPA a 8 = true)
    (hw : m.accessible .write a 8 = true) : memoryWrite m a v = some (m.write64 a v) := by
  rw [memoryWrite_original]
  exact ASL.Platform.memWrite_eq m a v ha hp hw

private def fetchName := Name.str `AslClosure.Image
  (`BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.fetch»).toString

open Lean.Elab.Tactic in
noncomputable def memoryFetch : Reference.State → Option (BitVec 32) := by
  run_tac (← getMainGoal).assign (mkConst fetchName)

open Lean.Elab.Tactic in
theorem memoryFetch_original : memoryFetch = ASL.Platform.fetch := by
  apply Eq.trans (b := LanguageReference.Image.«BinaryLCM.ASL.Platform.fetch»)
  · run_tac (← getMainGoal).assign (mkConst (fetchName ++ `corresponds))
  · exact LanguageReference.Image.«BinaryLCM.ASL.Platform.fetch».corresponds

theorem fetch_aligned_bytes (s : Reference.State) (ha : ASL.Platform.aligned s.pc 4 = true)
    (hp : ASL.Platform.fitsPA s.pc 4 = true) (hx : s.mem.accessible .fetch s.pc 4 = true) :
    memoryFetch s = some (Ports.readBytes s.mem s.pc 4) := by
  rw [memoryFetch_original,ASL.Platform.fetch_eq s ha hp hx,Ports.read_bytes_eq]

theorem store_aligned_bytes (m : Reference.Memory) (a : Reference.Address) (v : BitVec 64)
    (ha : ASL.Platform.aligned a 8 = true) (hp : ASL.Platform.fitsPA a 8 = true)
    (hw : m.accessible .write a 8 = true) : memoryWrite m a v = some (Ports.writeBytes m a v 8) := by
  rw [store_aligned m a v ha hp hw,Ports.write_bytes_eq m a v 8 (by decide)]

end AslClosure
