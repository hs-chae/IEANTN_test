import AslClosure.Interpreter
import ASLLang.Machine

namespace AslClosure.Legacy
open BinaryLCM.ASL
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

structure Procedure where
  name : String
  parameters : List (String × Ty)
  result : Ty
  body : Stmt

def bindArgs (params : List (String × Ty)) (vs : List Value) : Option Scope := do
  guard (params.length == vs.length)
  (params.zip vs).foldlM (init := []) fun frame ((name,ty),v) => do
    guard (accepts ty v)
    return (name,v)::frame

/-- Value-result projection for a non-polymorphic ASLi function. Its locals start fresh;
globals and constants pass through. Early return is the only normal function result. -/
def call (r : Rules) (p : Procedure) (caller : Env) (vs : List Value) : Option (Value × Env) := do
  let args ← bindArgs p.parameters vs
  let .returned s v := run r {caller with locals := [args]} (.block p.body) | none
  guard (accepts p.result v)
  return (v,{s with locals := caller.locals})

private def names : List String → Option (List String)
  | [x,"}",";"] => some [x]
  | x::","::rest => (names rest).map (x::·)
  | _ => none

def readEnum (src : String) : Option (String × Scope) := do
  let "enumeration" :: domain :: "{" :: tail := (Lexer.lines src).flatMap Prod.snd | none
  let members ← names tail
  guard (members.eraseDups.length == members.length)
  return (domain,members.zipIdx.map fun (k,i) => (k,.enum domain k i))

private def arm (width : Nat) : Lexer.Line → Option (Nat × String)
  | (8,["when",literal,"return",name,";"]) => do
    let (w,x) ← Lexer.literal literal
    guard (w == width)
    return (x,name)
  | _ => none

def alternatives (width : Nat) (xs : List (Nat × String)) : Arms :=
  xs.foldr (fun (x,k) tail => .arm width x none (.ret (.var k)) tail) .none

/-- Entire source, including header and formal parameter, indentation, selector, patterns,
returns and EOF. The particular instruction operand and its expected result are absent. -/
def parse (src : String) : Option Procedure := do
  let (0,[result,name,"(","bits","(",digit,")",arg,")"]) :: (4,["case",selector,"of"]) :: lines :=
    Lexer.lines src | none
  let w ← Lexer.decimal digit
  let cases ← lines.mapM (arm w)
  return ⟨name,[(arg,.bits w)],.enum result,.onCase (.var selector) (alternatives w cases)⟩

structure Library where
  constants : Scope
  functions : List (String × Procedure)

def compileLib (shift extend shiftType extendType : String) : Option Library := do
  let (s,ss) ← readEnum shiftType
  let (e,es) ← readEnum extendType
  let sp ← parse shift
  let ep ← parse extend
  guard (s != e && sp.name != ep.name && sp.result == .enum s && ep.result == .enum e)
  return ⟨ss ++ es,[(sp.name,sp),(ep.name,ep)]⟩

def library : Option Library := do
  let doc := SharedDocument.tree0
  compileLib (← XML.sharedBody doc "aarch64/instrs/integer/shiftreg/DecodeShift")
    (← XML.sharedBody doc "aarch64/instrs/extendreg/DecodeRegExtend")
    (← XML.sharedBody doc "aarch64/instrs/integer/shiftreg/ShiftType")
    (← XML.sharedBody doc "aarch64/instrs/extendreg/ExtendType")

theorem shiftType_source : XML.sharedBody SharedDocument.tree0
    "aarch64/instrs/integer/shiftreg/ShiftType" = some Input.shiftEnum := by rfl
theorem extendType_source : XML.sharedBody SharedDocument.tree0
    "aarch64/instrs/extendreg/ExtendType" = some Input.extendEnum := by rfl

def shifts : List String := ["ShiftType_LSL","ShiftType_LSR","ShiftType_ASR","ShiftType_ROR"]
def exts : List String := ["ExtendType_UXTB","ExtendType_UXTH","ExtendType_UXTW","ExtendType_UXTX",
  "ExtendType_SXTB","ExtendType_SXTH","ExtendType_SXTW","ExtendType_SXTX"]

def proc (name ty : String) (w : Nat) (labels : List String) : Procedure :=
  ⟨name,[("op",.bits w)],.enum ty,.onCase (.var "op") (alternatives w (labels.zipIdx.map Prod.swap))⟩

def enumValues (t : String) (names : List String) : Scope :=
  names.zipIdx.map fun (k,i) => (k,.enum t k i)

def standardLibrary : Library :=
  ⟨enumValues "ShiftType" shifts ++ enumValues "ExtendType" (exts.drop 4 ++ exts.take 4),
   [("DecodeShift",proc "DecodeShift" "ShiftType" 2 shifts),
    ("DecodeRegExtend",proc "DecodeRegExtend" "ExtendType" 3 exts)]⟩

theorem library_bound : library = some standardLibrary := by
  rw [library,SharedBindings.from_DecodeShift,SharedBindings.from_DecodeRegExtend,
    shiftType_source,extendType_source]
  rfl

attribute [irreducible] library

end AslClosure.Legacy
