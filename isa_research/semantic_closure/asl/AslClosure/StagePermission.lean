import AslClosure.StagePermissionSource

namespace AslClosure.Ports.Stage.Permission
open BinaryLCM.ASL Offside BinaryLCM.Reference
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

structure Bits where
  ap : BitVec 3
  xn : Bool
  pxn : Bool

/-- Failed writes are distinguished from failed reads/fetches by the original
PermissionFault call's write argument. -/
inductive Fault where
  | clear
  | denied (write : Bool)
  deriving DecidableEq, Repr

private structure Frame where
  wxn : Option Bool := none
  userR : Option Bool := none
  userW : Option Bool := none
  userXN : Option Bool := none
  priv : Option Bool := none
  pan : Option Bool := none
  r : Option Bool := none
  w : Option Bool := none
  xn : Option Bool := none
  fail : Option Bool := none
  failedRead : Option Bool := none
  second : Option Bool := none
  walk : Option Bool := none
  ip : Option (BitVec 52) := none

private def svc (readable writable xn wxn : Bool) (m : Memory.Access) (privilege : Option Bool) : Service Frame Fault where
  condition ts f := do
    if ts == ["(","PSTATE.EL","=","=","EL0","|","|","IsInHost","(",")","|","|","(","PSTATE.EL","=","=","EL1","&","&",
        "!","HaveNV2Ext","(",")",")","|","|","(","PSTATE.EL","=","=","EL1","&","&","HaveNV2Ext","(",")","&","&",
        "(","acctype","!","=","AccType_NV2REGISTER","|","|","!","ELIsInHost","(","EL2",")",")",")",")"] then some true
    else if ts == ["(","EL2Enabled","(",")","&","&","(","(","PSTATE.EL","=","=","EL1","&","&","HaveNVExt","(",")","&","&",
        "HCR_EL2.","<","NV",",","NV1",">","=","=","'11'",")","|","|","(","HaveNV2Ext","(",")","&","&",
        "acctype","=","=","AccType_NV2REGISTER","&","&","HCR_EL2.NV2","=","=","'1'",")",")",")"] then some false
    else match ts with
    | ["pan","=","=","'1'","&","&","user_r","&","&","ispriv","&","&","(","is_ldst","|","|","is_ats1xp",")"] =>
        return (← f.pan) && (← f.userR) && (← f.priv) && m != .fetch
    | ["ispriv"] => f.priv
    | ["HaveEL","(","EL3",")","&","&","IsSecure","(",")","&","&","NS","=","=","'1'","&","&",
        "SCR_EL3.SIF","=","=","'1'"] => return false
    | ["acctype","=","=","AccType_IFETCH"] => return m == .fetch
    | ["acctype","IN","{","AccType_ATOMICRW",",","AccType_ORDEREDRW",",","AccType_ORDEREDATOMICRW","}"] => return false
    | ["iswrite"] => return m == .write
    | ["acctype","=","=","AccType_DC","&","&","PSTATE.EL","!","=","EL0"] => return false
    | ["fail"] => f.fail
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["assert","!","ELUsingAArch32","(","S1TranslationRegime","(",")",")"] => return .next f
    | ["wxn","=","SCTLR","[","]",".WXN","=","=","'1'"] => return .next {f with wxn := some wxn}
    | ["priv_r","=","TRUE"] | ["priv_w","=","perms.ap","<","2",">","=","=","'0'"] => return .next f
    | ["user_r","=","perms.ap","<","1",">","=","=","'1'"] => return .next {f with userR := some readable}
    | ["user_w","=","perms.ap","<","2",":","1",">","=","=","'01'"] =>
        return .next {f with userW := some writable}
    | ["ispriv","=","AArch64.AccessIsPrivileged","(","acctype",")"] => return .next {f with priv := some (← privilege)}
    | ["pan","=","if","HavePANExt","(",")","then","PSTATE.PAN","else","'0'"] => return .next {f with pan := some false}
    | ["is_ldst","=","!","(","acctype","IN","{","AccType_DC",",","AccType_DC_UNPRIV",",","AccType_AT",",",
         "AccType_IFETCH","}",")"] | ["is_ats1xp","=","(","acctype","=","=","AccType_AT","&","&",
         "AArch64.ExecutingATS1xPInstr","(",")",")"] => return .next f
    | ["user_xn","=","perms.xn","=","=","'1'","|","|","(","user_w","&","&","wxn",")"] =>
        return .next {f with userXN := some (xn || ((← f.userW) && (← f.wxn)))}
    | ["priv_xn","=","perms.pxn","=","=","'1'","|","|","(","priv_w","&","&","wxn",")","|","|","user_w"] => return .next f
    | ["(","r",",","w",",","xn",")","=","(","user_r",",","user_w",",","user_xn",")"] =>
        return .next {f with r := f.userR,w := f.userW,xn := f.userXN}
    | ["fail","=","xn"] => return .next {f with fail := f.xn}
    | ["fail","=","!","w"] => return .next {f with fail := some (!(← f.w))}
    | ["fail","=","!","r"] => return .next {f with fail := some (!(← f.r))}
    | ["failedread","=","TRUE"] => return .next {f with failedRead := some true}
    | ["failedread","=","FALSE"] => return .next {f with failedRead := some false}
    | ["secondstage","=","FALSE"] => return .next {f with second := some false}
    | ["s2fs1walk","=","FALSE"] => return .next {f with walk := some false}
    | ["ipaddress","=","bits","(","52",")","UNKNOWN"] => return .next {f with ip := some 0}
    | ["return","AArch64.PermissionFault","(","ipaddress",",","boolean","UNKNOWN",",","level",",","acctype",",",
        "!","failedread",",","secondstage",",","s2fs1walk",")"] =>
        guard (f.ip.isSome && f.second == some false && f.walk == some false)
        return .returned f (.denied (!(← f.failedRead)))
    | ["return","AArch64.NoFault","(",")"] => return .returned f .clear
    | _ => none

private def evalCode (code : Code) (r w xn wxn : Bool) (mode : Memory.Access) (priv : Option Bool) :
    Option Fault := do
  let .returned _ value ← code.run (svc r w xn wxn mode priv) {} | none
  return value

def execute (p : Bits) (wxn : Bool) (mode : Memory.Access) : Option Fault := do
  evalCode (← Syntax.permissionPath) (p.ap.getLsbD 1) (p.ap.extractLsb' 1 2 == 1) p.xn wxn mode (Privilege.access mode 0)

def allowed (p : Bits) (wxn : Bool) : Memory.Access → Bool
  | .fetch => !(p.xn || ((p.ap.extractLsb' 1 2 == 1) && wxn))
  | .read => p.ap.getLsbD 1
  | .write => p.ap.extractLsb' 1 2 == 1

private theorem read_result (r w xn wxn : Bool) :
    evalCode cached r w xn wxn .read (some false) = some (if r then .clear else .denied false) := by
  cases r <;> rfl

private theorem write_result (r w xn wxn : Bool) :
    evalCode cached r w xn wxn .write (some false) = some (if w then .clear else .denied true) := by
  cases w <;> rfl

private theorem fetch_result (r w xn wxn : Bool) :
    evalCode cached r w xn wxn .fetch (some false) =
      some (if !(xn || (w && wxn)) then .clear else .denied false) := by
  cases xn <;> cases w <;> cases wxn <;> rfl

theorem result (p : Bits) (wxn : Bool) (m : Memory.Access) :
    execute p wxn m = some (if allowed p wxn m then .clear else .denied (m == .write)) := by
  rw [execute,parsed,Privilege.unprivileged]
  cases m
  · exact read_result .. 
  · exact write_result ..
  · exact fetch_result ..

end AslClosure.Ports.Stage.Permission
