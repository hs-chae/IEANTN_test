import AslClosure.EndianSource

namespace AslClosure.Legacy.Endian
open BinaryLCM.ASL
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

/-- Checked XML symbol selections for the procedure and all four declared EL constants. -/
def source : {s : List String // XML.sharedBody SharedDocument.tree0 "shared/functions/memory/BigEndian" =
    some (String.intercalate "\n" s)} := ⟨PlatformInputs.bigEndianText,SharedBindings.from_BigEndian⟩
def sourceLines : {ts : List Lexer.Line // source.val.flatMap Lexer.lines = ts} :=
  ⟨PlatformInputs.bigEndian,PlatformInputs.bigEndian_checked⟩
def parsed : {p : Offside.Code // Offside.procedureLines sourceLines.val "boolean BigEndian()" = some p} :=
  ⟨Platform.endianCode,Platform.endian_parsed⟩
def readLevels (text : String) : Option Scope := (Lexer.lines text).mapM fun line => do
  let (0,["constant","bits","(",w,")",name,"=",v,";"]) := line | none
  let n ← Lexer.decimal w
  let (width,x) ← Lexer.literal v
  guard (width == n)
  return (name,.bits n x)

private def operand : List String → Option Expr
  | ["PSTATE.E"] => some (.field (.var "PSTATE") "E")
  | ["PSTATE.EL"] => some (.field (.var "PSTATE") "EL")
  | ["SCTLR","[","]",fld] =>
    if fld == ".E0E" || fld == ".EE" then some (.field (.var "SCTLR[]") ((fld.drop 1).toString))
    else none
  | [x] => if let some (n,k) := Lexer.literal x then some (.lit (.bits n k)) else some (.var x)
  | _ => none

private def test (ts : List String) : Option Expr := do
  if ts == ["UsingAArch32","(",")"] then return .var "UsingAArch32()"
  let (a,b) := ts.span (fun s => s != "!" && s != "=")
  let op :: "=" :: rhs := b | none
  return .eqBits (op == "!") (← operand a) (← operand rhs)

private def atomic : List String → Option Stmt
  | ["boolean",v] => some (.declareBool v)
  | ["return",v] => some (.ret (.var v))
  | v :: "=" :: "(" :: rest => do
    guard (rest.getLast? == some ")")
    return .set v (← test rest.dropLast)
  | _ => none

def lower : Offside.Code → Option Stmt
  | .skip => some .skip
  | .atom ts => atomic ts
  | .seq a b => return .seq (← lower a) (← lower b)
  | .branch g a b => return .branch (← test g) (← lower a) (← lower b)
  | _ => none

def body : Option Stmt := lower parsed.val

def fieldTest (f k : String) : Expr := .eqBits true (.field (.var f) k) (.lit (.bits 1 0))
private def assignField (f k : String) : Stmt := .set "bigend" (fieldTest f k)
def plan : Stmt := .seq (.declareBool "bigend")
  (.seq (.branch (.var "UsingAArch32()") (assignField "PSTATE" "E")
          (.branch (.eqBits false (.field (.var "PSTATE") "EL") (.var "EL0"))
             (assignField "SCTLR[]" "E0E") (assignField "SCTLR[]" "EE")))
    (.ret (.var "bigend")))

def levelBindings : Scope := [("EL3",.bits 2 3),("EL2",.bits 2 2),("EL1",.bits 2 1),("EL0",.bits 2 0)]
theorem levels_loaded : readLevels elSource.val = some levelBindings := by rfl
theorem body_loaded : body = some plan := by rfl
attribute [irreducible] body

structure Inputs where
  using32 : Bool
  el : Option (BitVec 2)
  e : Option Bool
  e0e : Option Bool
  ee : Option Bool

private def bit (name : String) (v : Option Bool) := v.map (fun v => (name,1,v.toNat))
def state (i : Inputs) (levels : Scope) : Env :=
  ⟨[],[("UsingAArch32()",.bool i.using32),
       ("PSTATE",.recordBits ([i.el.map (fun v => ("EL",2,v.toNat)),bit "E" i.e].reduceOption)),
       ("SCTLR[]",.recordBits ([bit "E0E" i.e0e,bit "EE" i.ee].reduceOption))],levels⟩

def execute (r : Rules) (code : Stmt) (s : Env) : Option Bool := do
  let (.bool b,_) ← call r ⟨"BigEndian",[],.bool,code⟩ s [] | none
  return b

def chosen (i : Inputs) : Option Bool := do
  if i.using32 then i.e else
    let el ← i.el
    if el == 0 then i.e0e else i.ee

private local instance optionForall (p : Option α → Prop) [Decidable (p none)]
    [Decidable (∀ x, p (some x))] : Decidable (∀ x, p x) :=
  decidable_of_iff (p none ∧ ∀ x, p (some x)) ⟨fun h x => by cases x with
    | none => exact h.1
    | some a => exact h.2 a, fun h => ⟨h none,fun a => h (some a)⟩⟩

theorem selection (i : Inputs) : execute standard plan (state i levelBindings) = chosen i := by
  obtain ⟨u,el,e,e0e,ee⟩ := i
  exact (by decide +kernel : ∀ (u : Bool) (el : Option (BitVec 2)) (e e0e ee : Option Bool),
    execute standard plan (state ⟨u,el,e,e0e,ee⟩ levelBindings) = chosen ⟨u,el,e,e0e,ee⟩) u el e e0e ee

theorem el0_only (e0e e ee : Option Bool) :
    execute standard plan (state ⟨false,some 0,e,e0e,ee⟩ levelBindings) = e0e := by
  rw [selection]; rfl

theorem a32_only (el : Option (BitVec 2)) (e e0e ee : Option Bool) :
    execute standard plan (state ⟨true,el,e,e0e,ee⟩ levelBindings) = e := by
  rw [selection]; rfl

theorem higher_only (el : BitVec 2) (hn : el ≠ 0) (e e0e ee : Option Bool) :
    execute standard plan (state ⟨false,some el,e,e0e,ee⟩ levelBindings) = ee := by
  rw [selection]
  simp [chosen]
  intro h
  exact (hn h).elim

theorem dispatch : usesBody "BigEndian" = true := by unfold usesBody; decide +kernel

def profile (using32 : Bool) : Inputs :=
  ⟨using32,some 0,none,some Platform.Configuration.userPE.e0e,none⟩

noncomputable def sourced : Option Bool := do
  let r ← readRules
  guard (conditionRules && usesBody "BigEndian")
  let u ← BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult» .using32 {}
  execute r (← body) (state (profile u) (← readLevels elSource.val))

theorem profile_result : sourced = some false := by
  simp only [sourced,read_checked,condition_rules_checked,dispatch,body_loaded,levels_loaded,
    BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.using64]
  change execute standard plan (state (profile false) levelBindings) = _
  rw [selection]
  rfl

theorem sourced_equal : sourced = BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.bigEndian» := by
  exact profile_result.trans ((BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.bigEndian».corresponds.trans
    Platform.bigEndian_eq).symm)

end AslClosure.Legacy.Endian
