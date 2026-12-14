import AslClosure.WalkPostSource

namespace AslClosure.Ports.Tables.Post
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 50000

inductive Status | clear | af deriving DecidableEq,Repr

/-- Architectural fields observed on the access-flag early return. -/
structure Fault where
  status : Status
  level : Nat
  mode : Memory.Access
  write : Bool
  second : Bool
  s2fs1 : Bool
  deriving DecidableEq

private structure FaultVars where
  status : Option Status := none
  level : Option Nat := none
  mode : Option Memory.Access := none
  write : Option Bool := none
  second : Option Bool := none
  s2fs1 : Option Bool := none

private def mkSvc (args : Fault) : Service FaultVars Fault where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["FaultRecord","fault"] => return .next {}
    | ["fault.statuscode","=","statuscode"] => return .next {f with status := some args.status}
    | ["fault.level","=","level"] => return .next {f with level := some args.level}
    | ["fault.acctype","=","acctype"] => return .next {f with mode := some args.mode}
    | ["fault.write","=","write"] => return .next {f with write := some args.write}
    | ["fault.secondstage","=","secondstage"] => return .next {f with second := some args.second}
    | ["fault.s2fs1walk","=","s2fs1walk"] => return .next {f with s2fs1 := some args.s2fs1}
    | ["fault.domain","=","bits","(","4",")","UNKNOWN"] | ["fault.debugmoe","=","bits","(","4",")","UNKNOWN"]
    | ["fault.errortype","=","errortype"] | ["fault.ipaddress.NS","=","if","NS","then","'1'","else","'0'"]
    | ["fault.ipaddress.address","=","ipaddress"] | ["fault.extflag","=","extflag"] => return .next f
    | ["return","fault"] => return .returned f ⟨← f.status,← f.level,← f.mode,← f.write,← f.second,← f.s2fs1⟩
    | _ => none

def makeFault (v : Fault) : Option Fault := do
  let p ← Platform.VM.path .mkFault
  let .returned _ out ← p.run (mkSvc v) {} | none
  return out

theorem make_fault (v : Fault) : makeFault v = some v := by rw [makeFault,Platform.VM.parsed]; rfl

private def afSvc (record : Option Fault) : Service Unit Fault where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts _ := do
    match ts with
    | ["extflag","=","bit","UNKNOWN"] | ["errortype","=","bits","(","2",")","UNKNOWN"] => return .next ()
    | ["return","AArch64.CreateFaultRecord","(","Fault_AccessFlag",",","ipaddress",",","NS",",","level",",","acctype",",",
       "iswrite",",","extflag",",","errortype",",","secondstage",",","s2fs1walk",")"] => return .returned () (← record)
    | _ => none

def af (n : Nat) (m : Memory.Access) (wr s2 s1 : Bool) : Option Fault := do
  let p ← afPath
  let .returned _ out ← p.run (afSvc (makeFault ⟨.af,n,m,wr,s2,s1⟩)) () | none
  return out

theorem af_result (n : Nat) (m : Memory.Access) (wr s2 s1 : Bool) :
    af n m wr s2 s1 = some ⟨.af,n,m,wr,s2,s1⟩ := by rw [af,af_parsed,make_fault]; rfl

end AslClosure.Ports.Tables.Post
