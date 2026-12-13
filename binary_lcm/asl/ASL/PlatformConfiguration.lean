import ASL.PlatformHelperSyntax

/-! Armv8.0-A PE configuration evaluated in the 2019-12 v8.6 source release.
    Counterparts of IMPLEMENTATION_DEFINED choices are concrete data. No
    entry/input, memory output, or transition correspondence is a parameter. -/
namespace BinaryLCM.ASL.Platform.Configuration
open Offside
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure PE where
  revision : Nat
  el2 : Bool
  el3 : Bool
  any32 : Bool
  boot32 : Bool
  currentNRW : Bool
  secureOnly : Bool
  tbi0 : Bool
  tbi1 : Bool
  e0e : Bool
  alignmentCheck : Bool
  paBits : Nat
  deriving DecidableEq,Repr

def userPE : PE := ⟨0,false,false,false,false,false,false,false,false,false,true,48⟩

inductive Proc | hasVersion | haveEL | any32 | highest32 | a32el | stateK | state | el32
  | using32 | regime | secure | pac | mte | nv2 | vhe
  deriving DecidableEq, Repr

private def bracketDelta (ts : Tokens) : Int :=
  ts.foldl (fun n t => if t == "(" then n+1 else if t == ")" then n-1 else n) 0

/-- Parenthesized expressions may span physical lines. Preserve the tokens
    and indentation of the first line of the statement. -/
private def joins : List Line → Option Line → Int → Option (List Line)
  | [],none,_ => some []
  | [],some _,_ => none
  | (indent,ts)::ls,p,depth => do
    let (_,head) := p.getD (indent,[])
    let i := (p.getD (indent,[])).1
    let d := depth + bracketDelta ts
    guard (d ≥ 0)
    if d == 0 then return (i,head++ts) :: (← joins ls none 0)
    else joins ls (some (i,head++ts)) d

def body (source : List Line) (header : String) : Option Code := do
  procedureLines (← joins source none 0) header

def cfgPath : Proc → Option Code
  | .hasVersion => body PlatformInputs.cfgHasArchVersion "boolean HasArchVersion(ArchVersion version)"
  | .haveEL => body PlatformInputs.cfgHaveEL "boolean HaveEL(bits(2) el)"
  | .any32 => body PlatformInputs.cfgHaveAnyAArch32 "boolean HaveAnyAArch32()"
  | .highest32 => body PlatformInputs.cfgHighestELUsingAArch32 "boolean HighestELUsingAArch32()"
  | .a32el => body PlatformInputs.cfgHaveAArch32EL "boolean HaveAArch32EL(bits(2) el)"
  | .stateK => body PlatformInputs.cfgELStateUsingAArch32K "(boolean,boolean) ELStateUsingAArch32K(bits(2) el, boolean secure)"
  | .state => body PlatformInputs.cfgELStateUsingAArch32 "boolean ELStateUsingAArch32(bits(2) el, boolean secure)"
  | .el32 => body PlatformInputs.cfgELUsingAArch32 "boolean ELUsingAArch32(bits(2) el)"
  | .using32 => body PlatformInputs.cfgUsingAArch32 "boolean UsingAArch32()"
  | .regime => body PlatformInputs.cfgS1TranslationRegime "bits(2) S1TranslationRegime(bits(2) el)"
  | .secure => body PlatformInputs.cfgIsSecureBelowEL3 "boolean IsSecureBelowEL3()"
  | .pac => body PlatformInputs.cfgHavePACExt "boolean HavePACExt()"
  | .mte => body PlatformInputs.cfgHaveMTEExt "boolean HaveMTEExt()"
  | .nv2 => body PlatformInputs.cfgHaveNV2Ext "boolean HaveNV2Ext()"
  | .vhe => body PlatformInputs.cfgHaveVirtHostExt "boolean HaveVirtHostExt()"

private def code_hasVersion : Code := asl_checked_code% (cfgPath .hasVersion)
private def code_haveEL : Code := asl_checked_code% (cfgPath .haveEL)
private def code_any32 : Code := asl_checked_code% (cfgPath .any32)
private def code_highest32 : Code := asl_checked_code% (cfgPath .highest32)
private def code_a32el : Code := asl_checked_code% (cfgPath .a32el)
private def code_stateK : Code := asl_checked_code% (cfgPath .stateK)
private def code_state : Code := asl_checked_code% (cfgPath .state)
private def code_el32 : Code := asl_checked_code% (cfgPath .el32)
private def code_using32 : Code := asl_checked_code% (cfgPath .using32)
private def code_regime : Code := asl_checked_code% (cfgPath .regime)
private def code_secure : Code := asl_checked_code% (cfgPath .secure)
private def code_pac : Code := asl_checked_code% (cfgPath .pac)
private def code_mte : Code := asl_checked_code% (cfgPath .mte)
private def code_nv2 : Code := asl_checked_code% (cfgPath .nv2)
private def code_vhe : Code := asl_checked_code% (cfgPath .vhe)

def cfgCode : Proc → Code
  | .hasVersion => code_hasVersion
  | .haveEL => code_haveEL
  | .any32 => code_any32
  | .highest32 => code_highest32
  | .a32el => code_a32el
  | .stateK => code_stateK
  | .state => code_state
  | .el32 => code_el32
  | .using32 => code_using32
  | .regime => code_regime
  | .secure => code_secure
  | .pac => code_pac
  | .mte => code_mte
  | .nv2 => code_nv2
  | .vhe => code_vhe

theorem cfgParsed (p : Proc) : cfgPath p = some (cfgCode p) := by cases p <;> rfl

inductive V | flag (b : Bool) | level (n : Nat) | pair (known a32 : Bool) deriving DecidableEq,Repr

structure Args where
  el : Nat := 0
  version : Nat := 0
  secure : Bool := false
  deriving DecidableEq,Repr

private structure Vars where
  aarch32 : Option Bool := none
  known : Option Bool := none

abbrev Call := Proc → Args → Option V

private def flag (invoke : Call) (p : Proc) (a : Args := {}) : Option Bool := do
  let .flag v ← invoke p a | none
  pure v

private def elval : String → Option Nat
  | "EL0" => some 0 | "EL1" => some 1 | "EL2" => some 2 | "EL3" => some 3 | _ => none

private def arch : String → Option Nat
  | "ARMv8p0" => some 0 | "ARMv8p1" => some 1 | "ARMv8p2" => some 2 | "ARMv8p3" => some 3
  | "ARMv8p4" => some 4 | "ARMv8p5" => some 5 | "ARMv8p6" => some 6 | _ => none

private def service (cfg : PE) (proc : Proc) (arg : Args) (invoke : Call) : Service Vars V where
  condition ts _ := do
    match ts with
    | ["el","IN","{",a,",",b,"}"] => return arg.el == (← elval a) || arg.el == (← elval b)
    | ["el","!","=",a] => return arg.el != (← elval a)
    | ["!","HasArchVersion","(",name,")"] => return !(← flag invoke .hasVersion {version := ← arch name})
    | ["!","HaveEL","(","el",")"] => return !(← flag invoke .haveEL arg)
    | ["!","HaveAnyAArch32","(",")"] => return !(← flag invoke .any32)
    | ["HighestELUsingAArch32","(",")"] => flag invoke .highest32
    | ["!","HaveAArch32EL","(","el",")"] => return !(← flag invoke .a32el arg)
    | ["HaveEL","(",x,")"] => flag invoke .haveEL {el := ← elval x}
    | ["HaveEL","(","EL3",")","&","&","ELUsingAArch32","(","EL3",")","&","&","SCR.NS","=","=","'0'"] =>
      if !(← flag invoke .haveEL {el := 3}) then return false else none
    | ["HaveVirtHostExt","(",")","&","&","ELIsInHost","(","el",")"] =>
      if !(← flag invoke .vhe) then return false else none
    | ["HaveEL","(","EL2",")","&","&","(","!","HaveSecureEL2Ext","(",")","|","|",
       "HighestELUsingAArch32","(",")",")"] =>
      if !(← flag invoke .haveEL {el := 2}) then return false else none
    | _ => none
  «matches» _ _ _ := none
  atom ts v := do
    match ts with
    | ["return","TRUE"] => return .returned v (.flag true)
    | ["return","FALSE"] => return .returned v (.flag false)
    | ["return","EL1"] => return .returned v (.level 1)
    | ["return","el"] => return .returned v (.level arg.el)
    | ["return","version","=","=",name,"|","|","boolean","IMPLEMENTATION_DEFINED"] =>
      let rev ← arch name
      return .returned v (.flag (arg.version == rev || arg.version ≤ cfg.revision))
    | ["return","boolean","IMPLEMENTATION_DEFINED"] =>
      let b ← match proc with
        | .haveEL => pure (if arg.el == 2 then cfg.el2 else cfg.el3)
        | .any32 => pure cfg.any32
        | .highest32 => pure cfg.boot32
        | _ => none
      return .returned v (.flag b)
    | ["return","boolean","IMPLEMENTATION_DEFINED","\"","Secure","-","only","implementation","\""] =>
      return .returned v (.flag cfg.secureOnly)
    | ["return","(","TRUE",",","FALSE",")"] => return .returned v (.pair true false)
    | ["(","known",",","aarch32",")","=","ELStateUsingAArch32K","(","el",",","secure",")"] =>
      let .pair k b ← invoke .stateK arg | none
      return .next ⟨some b,some k⟩
    | ["assert","known"] => guard (← v.known); return .next v
    | ["assert","!","aarch32"] => guard (!(← v.aarch32)); return .next v
    | ["assert","aarch32"] => guard (← v.aarch32); return .next v
    | ["return","aarch32"] => return .returned v (.flag (← v.aarch32))
    | ["boolean","aarch32","=","(","PSTATE.nRW","=","=","'1'",")"] =>
      return .next {v with aarch32 := some cfg.currentNRW}
    | ["return","ELStateUsingAArch32","(","el",",","IsSecureBelowEL3","(",")",")"] =>
      return .returned v (← invoke .state {arg with secure := ← flag invoke .secure})
    | ["return","HasArchVersion","(",name,")"] =>
      return .returned v (← invoke .hasVersion {version := ← arch name})
    | ["return","(","HasArchVersion","(",name,")","&","&","HaveNVExt","(",")","&","&","boolean",
       "IMPLEMENTATION_DEFINED","\"","Has","support","for","Enhanced","Nested","Virtualization","\"",")"] =>
      if !(← flag invoke .hasVersion {version := ← arch name}) then return .returned v (.flag false) else none
    | _ => none

/-- Bounded evaluation of nested helper calls. The fixed, proved table below
    returns concrete values for every queried path; exhaustion returns failure. -/
private def callWith (table : Proc → Code) (cfg : PE) : Nat → Call
  | 0,_,_ => none
  | depth+1,p,a => do
    let .returned _ v ← (table p).run (service cfg p a (callWith table cfg depth)) {} | none
    pure v

/-- Read each helper's code from the actual source. A failed parse can never
    produce a value. The closed cache is used only to simplify proof replay. -/
def call := callWith (fun p => (cfgPath p).getD (.unsupported []))

theorem call_cache (cfg : PE) : call cfg = callWith cfgCode cfg := by
  have h : (fun p => (cfgPath p).getD (.unsupported [])) = cfgCode := by
    funext p; rw [cfgParsed]; rfl
  exact congrArg (fun f => callWith f cfg) h

def boolResult (p : Proc) (a : Args := {}) := flag (call userPE 12) p a

theorem haveEL0 : boolResult .haveEL {el := 0} = some true := by rw [boolResult,call_cache]; rfl
theorem regimeEL0 : call userPE 12 .regime {el := 0} = some (.level 1) := by rw [call_cache]; rfl
theorem using64 : boolResult .using32 = some false := by rw [boolResult,call_cache]; rfl
theorem level1_64 : boolResult .el32 {el := 1} = some false := by rw [boolResult,call_cache]; rfl
theorem noPAC : boolResult .pac = some false := by rw [boolResult,call_cache]; rfl
theorem noMTE : boolResult .mte = some false := by rw [boolResult,call_cache]; rfl
theorem noNV2 : boolResult .nv2 = some false := by rw [boolResult,call_cache]; rfl

end BinaryLCM.ASL.Platform.Configuration
