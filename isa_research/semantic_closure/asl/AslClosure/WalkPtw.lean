import AslClosure.WalkReadSource

namespace AslClosure.Ports.Tables.Read
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 60000
set_option maxHeartbeats 15000000

noncomputable def version (revision : Nat) :=
  LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult» .hasVersion {version := revision}

private theorem no_v82 : version 2 = some false := by
  rw [version,LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.boolResult,Platform.Configuration.call_cache]; rfl
private theorem no_v86 : version 6 = some false := by
  rw [version,LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.boolResult,Platform.Configuration.call_cache]; rfl

private def extSvc (v82 v86 : Option Bool) : Service Unit Bool where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts _ := do
    let left ← match ts with
      | ["return","(","HasArchVersion","(","ARMv8p2",")","&","&","boolean","IMPLEMENTATION_DEFINED","\"","Has","MPAM","extension","\"",")"] => some v82
      | ["return","(","HasArchVersion","(","ARMv8p6",")","&","&","HaveMPAMExt","(",")","&","&","boolean",
         "IMPLEMENTATION_DEFINED","\"","Has","enhanced","MPAM","extension","\"",")"] => some v86
      | _ => none
    if ← left then none else return .returned () false

noncomputable def extension (p : Proc) := do
  let .returned _ b ← (← path p).run (extSvc (version 2) (version 6)) () | none
  return b

theorem no_mpam : extension .baseExt = some false := by rw [extension,parsed,no_v82,no_v86]; rfl
theorem no_enhanced : extension .enhanced = some false := by rw [extension,parsed,no_v82,no_v86]; rfl

structure Mpam where
  ns : Bool
  partid : Nat
  pmg : Nat
  deriving DecidableEq

private structure DFrame where
  ns : Option Bool := none
  id : Option Nat := none
  group : Option Nat := none

private def defaultsSvc (secure : Bool) : Service DFrame Mpam where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["MPAMinfo","DefaultInfo"] => return .next {}
    | ["DefaultInfo.mpam_ns","=","if","secure","then","'0'","else","'1'"] => return .next {f with ns := some !secure}
    | ["DefaultInfo.partid","=","DefaultPARTID"] => return .next {f with id := some 0}
    | ["DefaultInfo.pmg","=","DefaultPMG"] => return .next {f with group := some 0}
    | ["return","DefaultInfo"] => return .returned f ⟨← f.ns,← f.id,← f.group⟩
    | _ => none

def defaultInfo (secure : Bool) : Option Mpam := do
  let .returned _ v ← (← path .defaults).run (defaultsSvc secure) {} | none
  return v

theorem default_info (secure : Bool) : defaultInfo secure = some ⟨!secure,0,0⟩ := by rw [defaultInfo,parsed]; rfl

private def currentSvc (base enhanced secure : Option Bool) (defaults : Bool → Option Mpam) : Service (Option Bool) Mpam where
  condition ts _ := match ts with
    | ["HaveEMPAMExt","(",")"] => enhanced
    | ["HaveMPAMExt","(",")","&","&","MPAMisEnabled","(",")"] => do if ← base then none else some false
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["bits","(","2",")","mpamel"] | ["boolean","validEL"] | ["boolean","securempam"] => return .next f
    | ["securempam","=","IsSecure","(",")"] => return .next (some (← secure))
    | ["return","DefaultMPAMinfo","(","securempam",")"] => return .returned f (← defaults (← f))
    | _ => none

noncomputable def currentInfo (_isFetch : Bool) : Option Mpam := do
  let .returned _ v ← (← path .current).run
    (currentSvc (extension .baseExt) (extension .enhanced) Entry.Regime.secure defaultInfo) none | none
  return v

theorem current_info (f : Bool) : currentInfo f = some ⟨true,0,0⟩ := by
  rw [currentInfo,parsed,no_mpam,no_enhanced,Entry.Regime.secure_value]
  change defaultInfo false = _
  exact default_info false

structure Descriptor where
  access : Memory.Access
  mpam : Mpam
  ptw : Bool
  s2fs1 : Bool
  second : Bool
  level : Nat
  deriving DecidableEq

private structure PFrame where
  access : Option Memory.Access := none
  mpam : Option Mpam := none
  ptw : Option Bool := none
  s2fs1 : Option Bool := none
  second : Option Bool := none
  level : Option Nat := none

private def descriptorSvc (access : Memory.Access) (second s2 : Bool) (level : Nat)
    (mpam : Bool → Option Mpam) : Service PFrame Descriptor where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["AccessDescriptor","accdesc"] => return .next {}
    | ["accdesc.acctype","=","acctype"] => return .next {f with access := some access}
    | ["accdesc.mpam","=","GenMPAMcurEL","(","acctype","IN","{","AccType_IFETCH",",","AccType_IC","}",")"] =>
      return .next {f with mpam := some (← mpam (access == .fetch))}
    | ["accdesc.page_table_walk","=","TRUE"] => return .next {f with ptw := some true}
    | ["accdesc.s2fs1walk","=","s2fs1walk"] => return .next {f with s2fs1 := some s2}
    | ["accdesc.secondstage","=","secondstage"] => return .next {f with second := some second}
    | ["accdesc.level","=","level"] => return .next {f with level := some level}
    | ["return","accdesc"] => return .returned f ⟨← f.access,← f.mpam,← f.ptw,← f.s2fs1,← f.second,← f.level⟩
    | _ => none

noncomputable def descriptor (access : Memory.Access) (second s2 : Bool) (level : Nat) : Option Descriptor := do
  let .returned _ v ← (← path .ptw).run (descriptorSvc access second s2 level currentInfo) {} | none
  return v

theorem table_access (access : Memory.Access) (second s2 : Bool) (level : Nat) :
    descriptor access second s2 level = some ⟨access,⟨true,0,0⟩,true,s2,second,level⟩ := by
  rw [descriptor,parsed]
  have eq : currentInfo = fun _ => some ⟨true,0,0⟩ := funext current_info
  rw [eq]
  rfl

end AslClosure.Ports.Tables.Read
