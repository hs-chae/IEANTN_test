import AslClosure.WalkFault

namespace AslClosure.Ports.Tables.Post
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 55000
set_option maxHeartbeats 12000000

private def noFaultSvc (made : Option Fault) : Service Unit Status where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts _ := do
    match ts with
    | ["ipaddress","=","bits","(","52",")","UNKNOWN"] | ["level","=","integer","UNKNOWN"]
    | ["acctype","=","AccType_NORMAL"] | ["iswrite","=","boolean","UNKNOWN"]
    | ["extflag","=","bit","UNKNOWN"] | ["errortype","=","bits","(","2",")","UNKNOWN"]
    | ["secondstage","=","FALSE"] | ["s2fs1walk","=","FALSE"] => return .next ()
    | ["return","AArch64.CreateFaultRecord","(","Fault_None",",","ipaddress",",","boolean","UNKNOWN",",","level",",",
       "acctype",",","iswrite",",","extflag",",","errortype",",","secondstage",",","s2fs1walk",")"] =>
      return .returned () (← made).status
    | _ => none

def noFault (unknown : Fault) : Option Status := do
  let p ← Platform.VM.path .noFault
  let .returned _ v ← p.run (noFaultSvc (makeFault {unknown with status := .clear,mode := .read,second := false,s2fs1 := false})) () | none
  return v

theorem no_fault_status (unknown : Fault) : noFault unknown = some .clear := by
  rw [noFault,Platform.VM.parsed,make_fault]
  rfl

private def featureSvc (rev : Option Bool) : Service Unit Bool where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts _ := do
    guard (ts == ["return","HasArchVersion","(","ARMv8p2",")"])
    return .returned () (← rev)

noncomputable def cnp : Option Bool := do
  let p ← cnpPath
  let .returned _ v ← p.run (featureSvc (Read.version 2)) () | none
  return v

theorem no_cnp : cnp = some false := by
  rw [cnp,cnp_parsed,Read.version,LanguageReference.Image.«BinaryLCM.ASL.Platform.Configuration.boolResult».corresponds,
    Platform.Configuration.boolResult,Platform.Configuration.call_cache]; rfl

end AslClosure.Ports.Tables.Post
