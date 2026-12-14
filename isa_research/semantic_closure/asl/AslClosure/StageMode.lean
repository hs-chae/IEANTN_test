import AslClosure.ControlReg
import AslClosure.StageSource
namespace AslClosure.Ports.Stage
open AslClosure.Legacy BinaryLCM.ASL

set_option maxRecDepth 48000
set_option maxHeartbeats 14000000

structure Controls where
  nv2 : Option Bool
  nv2Access : Option Bool
  stage2 : Option Bool
  el2M : Option Bool
  tge : Option Bool
  dc : Option Bool
  el1M : Option Bool
  currentM : Option Bool

private def andThen (x y : Option Bool) : Option Bool := do
  if ← x then y else some false

inductive Source
  | field (name : String) (expect : Bool)
  | «and» (a b : Source)
  deriving Repr, DecidableEq

def eval (v : String → Option Bool) : Source → Option Bool
  | .field name expect => return (← v name) == expect
  | .and a b => andThen (eval v a) (eval v b)

structure Program where
  nested : Source
  stage2 : Source
  current : Source
  deriving Repr, DecidableEq

private def readField (terms : List String) : Option Source := do
  let (lhs,rest) := terms.span (· != "=")
  let ["=","=",lit] := rest | none
  let (1,b) ← Lexer.literal lit | none
  let field ← match lhs with
    | [f] => some f
    | [bank,"[","]",f] => some (bank ++ "[]" ++ f)
    | _ => none
  return .field field (b == 1)

private def conjunction (terms : List String) : Option Source := do
  let (a,t) := terms.span (· != "&")
  let first ← readField a
  if t.isEmpty then return first
  let "&" :: "&" :: r := t | none
  let (b,t) := r.span (· != "&")
  let "&" :: "&" :: c := t | none
  return .and (.and first (← readField b)) (← readField c)

private def assignment (label : String) (l : Lexer.Line) : Option Source := do
  let (8,dst :: "=" :: rest) := l | none
  guard (dst == label && rest.getLast? == some ";")
  conjunction rest.dropLast

def parse (sourceLines : List String) : Option Program := do
  let [h,params,a,b,c,d,e,f] := (sourceLines.flatMap Lexer.lines).take 8 | none
  guard (h == (0,["AddressDescriptor","AArch64.FirstStageTranslate","(","bits","(","64",")","vaddress",",","AccType","acctype",",","boolean","iswrite",","]) &&
    params == (46,["boolean","wasaligned",",","integer","size",")"]))
  guard (a == (4,["if","HaveNV2Ext","(",")","&","&","acctype","=","=","AccType_NV2REGISTER","then"]) &&
    c == (4,["elsif","HasS2Translation","(",")","then"]) && e == (4,["else"]))
  return ⟨← assignment "s1_enabled" b,← assignment "s1_enabled" d,← assignment "s1_enabled" f⟩

def table : Program :=
  ⟨.field "SCTLR_EL2.M" true,
   .and (.and (.field "HCR_EL2.TGE" false) (.field "HCR_EL2.DC" false)) (.field "SCTLR_EL1.M" true),
   .field "SCTLR[].M" true⟩

def bindings (c : Controls) : String → Option Bool
  | "SCTLR_EL2.M" => c.el2M | "HCR_EL2.TGE" => c.tge | "HCR_EL2.DC" => c.dc
  | "SCTLR_EL1.M" => c.el1M | "SCTLR[].M" => c.currentM | _ => none

def run (p : Program) (c : Controls) : Option Bool := do
  if ← andThen c.nv2 c.nv2Access then eval (bindings c) p.nested
  else if ← c.stage2 then eval (bindings c) p.stage2
  else eval (bindings c) p.current

theorem on_current (c : Controls) (h : c.nv2 = some false) (s : c.stage2 = some false) :
    run table c = c.currentM := by
  obtain ⟨a,b,d,e,f,g,i,j⟩ := c
  simp_all only [run,andThen,table,eval,bindings]
  cases j <;> simp_all

theorem nested_only (c : Controls) (nv : c.nv2 = some true) (ac : c.nv2Access = some true) :
    run table c = c.el2M := by
  obtain ⟨a,b,d,e,f,g,i,j⟩ := c
  simp_all only [run,andThen,table,eval,bindings]
  cases e <;> simp_all

theorem stage2_mode (c : Controls) (nv : c.nv2 = some false) (s : c.stage2 = some true) :
    run table c = (do
      if ← c.tge then return false
      if ← c.dc then return false
      c.el1M) := by
  obtain ⟨a,b,d,e,f,g,i,j⟩ := c
  simp_all only [run,andThen,table,eval,bindings]
  cases f with
  | none => rfl
  | some f =>
    cases f <;> cases g with
    | none => rfl
    | some g => cases g <;> cases i <;> simp

theorem modeParsed : parse modeLines.val = some table := by decide +kernel
attribute [irreducible] parse

def modeLayout : Option (List Layout) :=
  let (bank,width,form,field) := StageInput.modeField
  parseLayouts [(bank,width,form,[field])]

theorem mode_bit : modeLayout = some [⟨"SCTLR_EL1",.any,[("M",0)]⟩] := by decide +kernel

noncomputable def currentM (banks : Banks) : Option Bool := do
  let (reg,word) ← viaCurrent banks [("EL",0)]
  fieldBit (← modeLayout) reg false word "M"

theorem currentM_el0 (banks : Banks) : currentM banks = some (banks.el1.getLsbD 0) := by
  rw [currentM,user_reg,mode_bit]
  rfl

open Lean Meta Elab Tactic BinaryLCM
noncomputable def hasStage2 : Reference.Memory.Access → Option Bool := by
  run_tac do
    let m ← getMainGoal
    withLocalDeclD `mode (mkConst ``Reference.Memory.Access) fun mode => do
      let p ← mkAppM ``ASL.Platform.VM.noStage2 #[mode]
      let some (_,left,_) := (← inferType p).eq? | throwError "expected noStage2 equality"
      m.assign (← mkLambdaFVars #[mode] left)

theorem noStage2 (mode : Reference.Memory.Access) : hasStage2 mode = some false :=
  ASL.Platform.VM.noStage2 mode

noncomputable def hasNV2 := BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult» .nv2 {}
theorem noNV2 : hasNV2 = some false :=
  (congrFun (congrFun BinaryLCM.LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds .nv2) {}).trans ASL.Platform.Configuration.noNV2

noncomputable def projected (mode : Reference.Memory.Access) (banks : Banks) : Option Bool := do
  let p ← parse modeLines.val
  run p ⟨hasNV2,none,hasStage2 mode,none,none,none,none,currentM banks⟩

theorem evaluated_mode (mode : Reference.Memory.Access) (banks : Banks) :
    projected mode banks = some (banks.el1.getLsbD 0) := by
  rw [projected,modeParsed]
  exact (on_current _ noNV2 (noStage2 mode)).trans (currentM_el0 banks)

end AslClosure.Ports.Stage
