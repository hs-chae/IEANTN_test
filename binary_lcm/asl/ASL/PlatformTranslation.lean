import ASL.PlatformConfiguration
import ASL.Architecture

namespace BinaryLCM.ASL.Platform
open Offside BinaryLCM.Reference
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-! The explicit stage-one port returns a non-secure normal-memory mapping
    of the routine's low addresses. Above it the official FullTranslate and
    TranslateAddress procedures run, including stage-two selection, debug
    checks and the outgoing virtual address. -/

def fitsPA (a : Address) (n : Nat) := decide (a.toNat + n ≤ 2^Configuration.userPE.paBits)

structure Descriptor where
  address : Address
  fault : Bool
  shareable : Bool

def stage1 (m : Reference.Memory) (a : Address) (n : Nat) (access : Reference.Memory.Access) :
    Descriptor := ⟨a,!(fitsPA a n && m.accessible access a n),false⟩

namespace VM
inductive Proc | full | translate | debug | generate | generateFrom | noFault | mkFault
  | hasStage2 | el2 | halt | isFault deriving DecidableEq, Repr

def path : Proc → Option Code
  | .full => Configuration.body PlatformInputs.vmFullTranslate "AddressDescriptor AArch64.FullTranslate(bits(64) vaddress, AccType acctype, boolean iswrite, boolean wasaligned, integer size)"
  | .translate => Configuration.body PlatformInputs.vmTranslateAddress "AddressDescriptor AArch64.TranslateAddress(bits(64) vaddress, AccType acctype, boolean iswrite, boolean wasaligned, integer size)"
  | .debug => Configuration.body PlatformInputs.vmCheckDebug "FaultRecord AArch64.CheckDebug(bits(64) vaddress, AccType acctype, boolean iswrite, integer size)"
  | .generate => Configuration.body PlatformInputs.vmGenerateDebugExceptions "boolean AArch64.GenerateDebugExceptions()"
  | .generateFrom => Configuration.body PlatformInputs.vmGenerateDebugExceptionsFrom "boolean AArch64.GenerateDebugExceptionsFrom(bits(2) from, boolean secure, bit mask)"
  | .noFault => Configuration.body PlatformInputs.vmNoFault "FaultRecord AArch64.NoFault()"
  | .mkFault => Configuration.body PlatformInputs.vmCreateFaultRecord "FaultRecord AArch64.CreateFaultRecord(Fault statuscode, bits(52) ipaddress, boolean NS, integer level, AccType acctype, boolean write, bit extflag, bits(2) errortype, boolean secondstage, boolean s2fs1walk)"
  | .hasStage2 => Configuration.body PlatformInputs.vmHasS2Translation "boolean HasS2Translation()"
  | .el2 => Configuration.body PlatformInputs.vmEL2Enabled "boolean EL2Enabled()"
  | .halt => Configuration.body PlatformInputs.vmHaltOnBreakpointOrWatchpoint "boolean HaltOnBreakpointOrWatchpoint()"
  | .isFault => Configuration.body PlatformInputs.vmIsFault "boolean IsFault(AddressDescriptor addrdesc)"
private def code_full : Code := asl_checked_code% (path .full)
private def code_translate : Code := asl_checked_code% (path .translate)
private def code_debug : Code := asl_checked_code% (path .debug)
private def code_generate : Code := asl_checked_code% (path .generate)
private def code_generateFrom : Code := asl_checked_code% (path .generateFrom)
private def code_noFault : Code := asl_checked_code% (path .noFault)
private def code_mkFault : Code := asl_checked_code% (path .mkFault)
private def code_hasStage2 : Code := asl_checked_code% (path .hasStage2)
private def code_el2 : Code := asl_checked_code% (path .el2)
private def code_halt : Code := asl_checked_code% (path .halt)
private def code_isFault : Code := asl_checked_code% (path .isFault)

def code : Proc → Code
  | .full => code_full
  | .translate => code_translate
  | .debug => code_debug
  | .generate => code_generate
  | .generateFrom => code_generateFrom
  | .noFault => code_noFault
  | .mkFault => code_mkFault
  | .hasStage2 => code_hasStage2
  | .el2 => code_el2
  | .halt => code_halt
  | .isFault => code_isFault

theorem parsed (p : Proc) : path p = some (code p) := by cases p <;> rfl

private structure FVars where
  status : Option Bool := none
  dside : Option Bool := none
  generate : Option Bool := none
  halt : Option Bool := none

private def modeName : Reference.Memory.Access → String
  | .read | .write => "AccType_NORMAL"
  | .fetch => "AccType_IFETCH"

private def forgetFaultField (lhs : String) (rhs : Tokens) :=
  match lhs,rhs with
  | "fault.domain",["bits","(","4",")","UNKNOWN"] | "fault.debugmoe",["bits","(","4",")","UNKNOWN"]
  | "fault.errortype",["errortype"] | "fault.ipaddress.address",["ipaddress"]
  | "fault.ipaddress.NS",["if","NS","then","'1'","else","'0'"] | "fault.level",["level"]
  | "fault.acctype",["acctype"] | "fault.write",["write"] | "fault.extflag",["extflag"]
  | "fault.secondstage",["secondstage"] | "fault.s2fs1walk",["s2fs1walk"] => true
  | _,_ => false

private def statusService (p : Proc) (mode : Reference.Memory.Access) (status : Bool)
    (invoke : Proc → Bool → Option Bool) : Service FVars Bool where
  condition ts f := do
    match ts with
    | ["OSLSR_EL1.OSLK","=","=","'1'","|","|","DoubleLockStatus","(",")","|","|","Halted","(",")"] =>
      return true  -- OS lock asserted
    | ["HaveNV2Ext","(",")","&","&","acctype","=","=",name] =>
      return (← Configuration.boolResult .nv2) && modeName mode == name
    | ["generate_exception","|","|","halt"] => return (← f.generate) || (← f.halt)
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["return","FALSE"] => return .returned f false
    | ["return","addrdesc.fault.statuscode","!","=","Fault_None"] => return .returned f status
    | ["return","HaveEL","(","EL2",")","&","&","(","!","HaveEL","(","EL3",")","|","|","SCR_EL3.NS",
       "=","=","'1'","|","|","IsSecureEL2Enabled","(",")",")"] =>
      if !(← Configuration.boolResult .haveEL {el := 2}) then return .returned f false else none
    | ["return","(","EL2Enabled","(",")","&","&","!","IsInHost","(",")","&","&","PSTATE.EL",
       "IN","{","EL0",",","EL1","}",")"] =>
      if !(← invoke .el2 false) then return .returned f false else none
    | ["return","HaltingAllowed","(",")","&","&","EDSCR.HDE","=","=","'1'","&","&","OSLSR_EL1.OSLK",
       "=","=","'0'"] =>
      -- Functional projection is independent of the external halting-enable input.
      let hde := false; let unlocked := false
      return .returned f (status && hde && unlocked)
    | ["return","AArch64.GenerateDebugExceptionsFrom","(","PSTATE.EL",",","IsSecure","(",")",",","PSTATE.D",")"] =>
      return .returned f (← invoke .generateFrom false)
    | ["FaultRecord","fault","=","AArch64.NoFault","(",")"] => return .next {f with status := some (← invoke .noFault false)}
    | ["d_side","=","(","acctype","!","=",name,")"] => return .next {f with dside := some (modeName mode != name)}
    | ["generate_exception","=","AArch64.GenerateDebugExceptions","(",")","&","&","MDSCR_EL1.MDE","=","=","'1'"] =>
      let mde := false
      return .next {f with generate := some ((← invoke .generate false) && mde)}
    | ["halt","=","HaltOnBreakpointOrWatchpoint","(",")"] => return .next {f with halt := some (← invoke .halt status)}
    | ["FaultRecord","fault"] => return .next {f with status := none}
    | ["fault.statuscode","=","statuscode"] => return .next {f with status := some status}
    | ["return","fault"] => return .returned f (← f.status)
    | ["return","AArch64.CreateFaultRecord","(","Fault_None",",","ipaddress",",","boolean","UNKNOWN",",",
       "level",",","acctype",",","iswrite",",","extflag",",","errortype",",","secondstage",",","s2fs1walk",")"] =>
      return .returned f (← invoke .mkFault false)
    | lhs :: "=" :: rhs =>
      if p == .mkFault && forgetFaultField lhs rhs then return .next f
      guard (p == .noFault)
      guard ([(("ipaddress" : String),["bits","(","52",")","UNKNOWN"]),("level",["integer","UNKNOWN"]),
        ("acctype",["AccType_NORMAL"]),("iswrite",["boolean","UNKNOWN"]),("extflag",["bit","UNKNOWN"]),
        ("errortype",["bits","(","2",")","UNKNOWN"]),("secondstage",["FALSE"]),
        ("s2fs1walk",["FALSE"])].contains (lhs,rhs))
      return .next f
    | _ => none

private def flagCallWith (table : Proc → Code) (mode : Reference.Memory.Access) : Nat → Proc → Bool → Option Bool
  | 0,_,_ => none
  | n+1,p,b => do
    let .returned _ v ← (table p).run (statusService p mode b (flagCallWith table mode n)) {} | none
    pure v

private def fromSource (p : Proc) := (path p).getD (.unsupported [])

private theorem code_cache : fromSource = code := by funext p; rw [fromSource,parsed]; rfl

private abbrev flagCall := flagCallWith fromSource

theorem noStage2 (mode : Reference.Memory.Access) :
    flagCall mode 8 .hasStage2 false = some false := by unfold flagCall; rw [code_cache]; cases mode <;> rfl

theorem debug_clear (mode : Reference.Memory.Access) (externalHaltingAllowed : Bool) :
    flagCall mode 8 .debug externalHaltingAllowed = some false := by
  unfold flagCall; rw [code_cache]; cases mode <;> cases externalHaltingAllowed <;> rfl

private theorem fault_projection (mode : Reference.Memory.Access) (b : Bool) :
    flagCall mode 8 .isFault b = some b := by unfold flagCall; rw [code_cache]; cases mode <;> cases b <;> rfl

structure FullVars where
  stage1 : Option Descriptor := none
  result : Option Descriptor := none
  vaddress : Option Address := none

private def translateSvc (table : Proc → Code) (kind : Reference.Memory.Access) (a : Address)
    (first full : Option Descriptor) (halting : Bool) : Service FullVars Descriptor where
  condition ts f := do
    match ts with
    | ["!","IsFault","(","S1",")","&","&","!","(","HaveNV2Ext","(",")","&","&","acctype","=","=",
       name,")","&","&","HasS2Translation","(",")"] =>
      return !(← flagCallWith table kind 8 .isFault (← f.stage1).fault) &&
        !((← Configuration.boolResult .nv2) && modeName kind == name) && (← flagCallWith table kind 8 .hasStage2 false)
    | ["!","(","acctype","IN","{",x,",",y,",",z,"}",")","&","&","!","IsFault","(","result",")"] =>
      return ![x,y,z].contains (modeName kind) && !(← flagCallWith table kind 8 .isFault (← f.result).fault)
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["S1","=","AArch64.FirstStageTranslate","(","vaddress",",","acctype",",","iswrite",",","wasaligned",",","size",")"] =>
      return .next {f with stage1 := some (← first)}
    | ["result","=","S1"] => return .next {f with result := some (← f.stage1)}
    | ["result","=","AArch64.FullTranslate","(","vaddress",",","acctype",",","iswrite",",","wasaligned",",","size",")"] =>
      return .next {f with result := some (← full)}
    | ["result.fault","=","AArch64.CheckDebug","(","vaddress",",","acctype",",","iswrite",",","size",")"] =>
      return .next {f with result := some { (← f.result) with fault := ← flagCallWith table kind 8 .debug halting}}
    | ["result.vaddress","=","ZeroExtend","(","vaddress",")"] => return .next {f with vaddress := some a}
    | ["return","result"] => return .returned f (← f.result)
    | _ => none

private def translateWith (table : Proc → Code) (kind : Reference.Memory.Access) (va : Address) (d : Descriptor) (halting : Bool) :
    Option (FullVars × Descriptor) := do
  let .returned _ intermediate ← (table .full).run (translateSvc table kind va (some d) none halting) {} | none
  let .returned f result ← (table .translate).run (translateSvc table kind va none (some intermediate) halting) {} | none
  pure (f,result)

def translate := translateWith fromSource

theorem translate_result (kind : Reference.Memory.Access) (va : Address) (d : Descriptor) (h : Bool) :
    translate kind va d h = some (⟨none,some d,some va⟩,d) := by
  unfold translate; rw [code_cache]
  obtain ⟨a,f,s⟩ := d
  cases kind <;> cases f <;> cases h <;> rfl

end VM

def translated (m : Reference.Memory) (a : Address) (n : Nat) (mode : Reference.Memory.Access) :
    Option Descriptor := (VM.translate mode a (stage1 m a n mode) false).map Prod.snd

theorem translated_eq (m : Reference.Memory) (a : Address) (n : Nat) (mode : Reference.Memory.Access) :
    translated m a n mode = some (stage1 m a n mode) := by rw [translated,VM.translate_result]; rfl

end BinaryLCM.ASL.Platform
