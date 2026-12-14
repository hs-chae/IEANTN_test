import AslClosure.StageSyntax
import ASL.PlatformTranslation

namespace AslClosure.Ports.Stage.Privilege
open BinaryLCM.ASL Offside BinaryLCM.Reference
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private def levelCode := asl_checked_code% Syntax.levelPath
private def privilegeCode := asl_checked_code% Syntax.privilegePath
theorem level_parsed : Syntax.levelPath = some levelCode := by rfl
theorem privilege_parsed : Syntax.privilegePath = some privilegeCode := by rfl

private def label : Memory.Access → String
  | .fetch => "AccType_IFETCH"
  | .read | .write => "AccType_NORMAL"

private def levelService (mode : Memory.Access) (current : BitVec 2) : Service Unit (BitVec 2) where
  condition ts _ := match ts with
    | ["acctype","=","=",name] => some (label mode == name)
    | _ => none
  «matches» _ _ _ := none
  atom ts s := match ts with
    | ["return","EL0"] => some (.returned s 0)
    | ["return","EL2"] => some (.returned s 2)
    | ["return","PSTATE.EL"] => some (.returned s current)
    | _ => none

def level (m : Memory.Access) (current : BitVec 2) : Option (BitVec 2) := do
  let p ← Syntax.levelPath
  let .returned _ el ← p.run (levelService m current) () | none
  return el

theorem current_level (m : Memory.Access) (el : BitVec 2) : level m el = some el := by
  rw [level,level_parsed]
  cases m <;> rfl

private structure Frame where
  el : Option (BitVec 2) := none
  priv : Option Bool := none

private def service (mode : Memory.Access) (current : BitVec 2) : Service Frame Bool where
  condition ts f := match ts with
    | ["el","=","=","EL0"] => do return (← f.el) == 0
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["el","=","AArch64.AccessUsesEL","(","acctype",")"] =>
      return .next {f with el := some (← level mode current)}
    | ["ispriv","=","FALSE"] => return .next {f with priv := some false}
    | ["return","ispriv"] => return .returned f (← f.priv)
    | _ => none

def access (m : Memory.Access) (current : BitVec 2) : Option Bool := do
  let p ← Syntax.privilegePath
  let .returned _ b ← p.run (service m current) {} | none
  return b

theorem unprivileged (m : Memory.Access) : access m 0 = some false := by
  rw [access,privilege_parsed]
  simp only [privilegeCode,Code.run,service,current_level,Option.bind_eq_bind,Option.bind_some]
  rfl

end AslClosure.Ports.Stage.Privilege
