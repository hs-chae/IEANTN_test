import AslClosure.WalkInputs
import AslClosure.CacheRegisters

namespace AslClosure.Ports.Tables.Entry.Regime
open BinaryLCM BinaryLCM.ASL Offside
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000

open Lean Elab Command WalkInputs in
run_cmd do
  let some val := (← getConstInfo ``SharedDocument.raw0).value? true | throwError "missing archive"
  let .lit (.strVal raw) := val | throwError "missing archived literal"
  for (span,part,lines) in [(secureSpan,secureRaw,secure),(hostSpan,hostRaw,host),(secureEL2Span,secureEL2Raw,secureEL2)] do
    unless raw.toUTF8.extract span.1 span.2 == part.toUTF8 &&
        Stage.Syntax.archiveCharacters part == some (String.intercalate "\n" lines) do
      throwError "security-state helper differs"

inductive Proc | secure | secureEl2 | host deriving DecidableEq
def path : Proc → Option Code
  | .secure => Stage.Syntax.source WalkInputs.secure "boolean IsSecure()"
  | .secureEl2 => Stage.Syntax.source WalkInputs.secureEL2 "boolean IsSecureEL2Enabled()"
  | .host => Stage.Syntax.source WalkInputs.host "boolean ELIsInHost(bits(2) el)"
private def s := asl_checked_code% (path .secure)
private def e := asl_checked_code% (path .secureEl2)
private def h := asl_checked_code% (path .host)
def code : Proc → Code | .secure => s | .secureEl2 => e | .host => h
theorem parsed (p : Proc) : path p = some (code p) := by cases p <;> rfl

noncomputable def flag (p : Platform.Configuration.Proc) (level : Nat := 0) : Option Bool :=
  LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult» p {el := level}
theorem no_el2 : flag .haveEL 2 = some false := by
  rw [flag,LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.boolResult,Platform.Configuration.call_cache]; rfl
theorem no_el3 : flag .haveEL 3 = some false := by
  rw [flag,LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.boolResult,Platform.Configuration.call_cache]; rfl
theorem not_secure : flag .secure = some false := by
  rw [flag,LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.boolResult,Platform.Configuration.call_cache]; rfl
theorem no_vhe : flag .vhe = some false := by
  rw [flag,LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.boolResult,Platform.Configuration.call_cache]; rfl

private def unsupportedRight (left : Option Bool) : Option Bool := do
  if ← left then none else some false

private def secureSvc (el3 below : Option Bool) : Service Unit Bool where
  condition ts _ := match ts with
    | ["HaveEL","(","EL3",")","&","&","!","UsingAArch32","(",")","&","&","PSTATE.EL","=","=","EL3"]
    | ["HaveEL","(","EL3",")","&","&","UsingAArch32","(",")","&","&","PSTATE.M","=","=","M32_Monitor"] => unsupportedRight el3
    | _ => none
  «matches» _ _ _ := none
  atom ts _ := match ts with
    | ["return","IsSecureBelowEL3","(",")"] => do return .returned () (← below)
    | ["return","TRUE"] => some (.returned () true)
    | _ => none

private def el2Svc (el2 : Option Bool) : Service Unit Bool where
  condition ts _ := match ts with
    | ["HaveEL","(","EL2",")","&","&","HaveSecureEL2Ext","(",")"] => unsupportedRight el2
    | _ => none
  «matches» _ _ _ := none
  atom ts _ := match ts with
    | ["return","FALSE"] => some (.returned () false)
    | _ => none

private def hostSvc (el2 below vhe : Option Bool) : Service Unit Bool where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts _ := do
    guard (ts == ["return","(","(","IsSecureEL2Enabled","(",")","|","|","!","IsSecureBelowEL3","(",")",")","&","&",
      "HaveVirtHostExt","(",")","&","&","!","ELUsingAArch32","(","EL2",")","&","&","HCR_EL2.E2H","=","=","'1'",
      "&","&","(","el","=","=","EL2","|","|","(","el","=","=","EL0","&","&","HCR_EL2.TGE","=","=","'1'",")",")",")"])
    let left ← if ← el2 then some true else below.map (!·)
    if !left then return .returned () false
    return .returned () (← unsupportedRight vhe)

private def eval (p : Code) (svc : Service Unit Bool) : Option Bool := do
  let .returned _ v ← p.run svc () | none
  return v

noncomputable def secure : Option Bool := do eval (← path .secure) (secureSvc (flag .haveEL 3) (flag .secure))
noncomputable def secureEl2 : Option Bool := do eval (← path .secureEl2) (el2Svc (flag .haveEL 2))
noncomputable def host : Option Bool := do eval (← path .host) (hostSvc secureEl2 (flag .secure) (flag .vhe))

theorem secure_value : secure = some false := by rw [secure,parsed,no_el3,not_secure]; rfl
theorem el2_value : secureEl2 = some false := by rw [secureEl2,parsed,no_el2]; rfl
theorem guest : host = some false := by rw [host,parsed,el2_value,not_secure,no_vhe]; rfl

end AslClosure.Ports.Tables.Entry.Regime
