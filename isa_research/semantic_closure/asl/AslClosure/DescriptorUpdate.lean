import AslClosure.StageSyntax

namespace AslClosure.Ports.Stage.Update
open BinaryLCM.ASL Offside

set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

private def cached := asl_checked_code% Syntax.updatePath

theorem parsed : Syntax.updatePath = some cached := by rfl

/-- The two local Boolean variables are separate from the arbitrary external
machine, table bytes, and incoming architectural fault record. -/
structure Frame (σ : Type) where
  af : Option Bool := none
  ap : Option Bool := none
  external : σ

private def svc (fault : ρ) (faulted : Bool) (mayAF mayAP : Option Bool) (rest : Service (Frame σ) ρ) :
    Service (Frame σ) ρ where
  condition ts f := match ts with
    | ["result.AF"] => mayAF
    | ["result.AP","&","&","fault.statuscode","=","=","Fault_None"] => do return (← mayAP) && !faulted
    | ["hw_update_AF","|","|","hw_update_AP"] => do return (← f.af) || (← f.ap)
    | _ => rest.condition ts f
  «matches» := rest.matches
  atom ts f := match ts with
    | ["boolean","hw_update_AF","=","FALSE"] => some (.next {f with af := some false})
    | ["boolean","hw_update_AP","=","FALSE"] => some (.next {f with ap := some false})
    | ["return","fault"] => some (.returned f fault)
    | _ => rest.atom ts f

def runFields (fault : ρ) (faulted : Bool) (mayAF mayAP : Option Bool) (s : σ) (rest : Service (Frame σ) ρ) :
    Option (σ × ρ) := do
  let code ← Syntax.updatePath
  let .returned f result ← code.run (svc fault faulted mayAF mayAP rest) ⟨none,none,s⟩ | none
  return (f.external,result)

def run (fault : ρ) (faulted mayAF mayAP : Bool) (s : σ) (rest : Service (Frame σ) ρ) :=
  runFields fault faulted (some mayAF) (some mayAP) s rest

theorem missing_af (fault : ρ) (faulted : Bool) (ap : Option Bool) (s : σ) (rest : Service (Frame σ) ρ) :
    runFields fault faulted none ap s rest = none := by rw [runFields,parsed]; rfl

theorem missing_ap (fault : ρ) (faulted : Bool) (s : σ) (rest : Service (Frame σ) ρ) :
    runFields fault faulted (some false) none s rest = none := by rw [runFields,parsed]; rfl

/-- No descriptor fetch, write, second-stage walk, or choice is demanded in
this case, even if the incoming fault is pending and all those services fail. -/
theorem no_update (fault : ρ) (faulted : Bool) (s : σ) (rest : Service (Frame σ) ρ) :
    run fault faulted false false s rest = some (s,fault) := by
  rw [run,runFields,parsed]
  rfl

theorem no_update_evaluates (fault : ρ) (faulted : Bool) (s : σ) (rest : Service (Frame σ) ρ) :
    Evaluates (svc fault faulted (some false) (some false) rest) cached ⟨none,none,s⟩
      (.returned ⟨some false,some false,s⟩ fault) := run_iff.mp rfl

end AslClosure.Ports.Stage.Update
