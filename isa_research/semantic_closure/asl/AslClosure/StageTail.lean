import AslClosure.StageTailSource

namespace AslClosure.Ports.Stage.Tail
open BinaryLCM.ASL Offside BinaryLCM.Reference
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

structure Record (π δ : Type) where
  descriptor : Platform.Descriptor
  perms : π
  level : Nat
  ns : Bool
  update : δ

abbrev Check (π : Type) := π → Address → Nat → Bool → Memory.Access → Bool → Option Bool
abbrev Update (δ : Type) := δ → Bool → Bool → Address → Memory.Access → Bool → Bool → Bool → Option Bool

structure Frame where
  fault : Bool
  hwWalk : Option Bool := none
  s2Walk : Option Bool := none

private def svc (permission : Bool) (checked : Option Bool)
    (updated : Bool → Bool → Bool → Option Bool) : Service Frame Bool where
  condition ts f := if ts == ["(","(","!","wasaligned","&","&","acctype","!","=","AccType_IFETCH",")","|","|","(",
        "acctype","=","=","AccType_DCZVA",")",")","&","&","!","IsFault","(","S1.addrdesc",")",
        "&","&","S1.addrdesc.memattrs.memtype","=","=","MemType_Device"] then some false
    else match ts with
    | ["!","IsFault","(","S1.addrdesc",")","&","&","UsingAArch32","(",")","&","&",
        "HaveTrapLoadStoreMultipleDeviceExt","(",")","&","&","AArch32.ExecutingLSMInstr","(",")"] =>
        some false -- The PE is in AArch64 state.

    | ["!","IsFault","(","S1.addrdesc",")","&","&","permissioncheck"] => some (!f.fault && permission)
    | ["(","!","IsFault","(","S1.addrdesc",")","&","&","S1.addrdesc.memattrs.memtype","=","=",
        "MemType_Device","&","&","acctype","=","=","AccType_IFETCH",")"] => some false
    | _ => none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["S1.addrdesc.fault","=","AArch64.CheckPermission","(","S1.perms",",","vaddress",",","S1.level",",",
        "S1.addrdesc.paddress.NS",",","acctype",",","iswrite",")"] =>
        return .next {f with fault := ← checked}
    | ["hwupdatewalk","=","FALSE"] => return .next {f with hwWalk := some false}
    | ["s2fs1walk","=","FALSE"] => return .next {f with s2Walk := some false}
    | ["S1.addrdesc.fault","=","AArch64.CheckAndUpdateDescriptor","(","S1.descupdate",",","S1.addrdesc.fault",",",
        "secondstage",",","vaddress",",","acctype",",","iswrite",",","s2fs1walk",",","hwupdatewalk",")"] =>
        return .next {f with fault := ← updated f.fault (← f.s2Walk) (← f.hwWalk)}
    | ["return","S1.addrdesc"] => return .returned f f.fault
    | _ => none

private def eval (code : Code) (fault permission : Bool) (checked : Option Bool)
    (updated : Bool → Bool → Bool → Option Bool) : Option Bool := do
  let .returned _ f ← code.run (svc permission checked updated) ⟨fault,none,none⟩ | none
  return f

def execute (r : Request) (d : Record π δ) (permission : Bool) (check : Check π) (update : Update δ) :
    Option Platform.Descriptor := do
  let code ← path
  let fault ← eval code d.descriptor.fault permission
    (check d.perms r.address d.level d.ns r.mode r.write)
    (fun f s2 hw => update d.update f false r.address r.mode r.write s2 hw)
  return {d.descriptor with fault}

private theorem eval_result (fault permission : Bool) (c : Option Bool)
    (u : Bool → Bool → Bool → Option Bool) :
    eval cached fault permission c u = (do
      let status ← if !fault && permission then c else some fault
      u status false false) := by
  let rest := fun f w h => if w || h then u f w h else if f then u true false false else u false false false
  have he : u = rest := by funext f w h; cases f <;> cases w <;> cases h <;> rfl
  rw [he]
  dsimp only [rest]
  generalize u true false false = t
  generalize u false false false = b
  cases c with
  | none => cases fault <;> cases permission <;> cases t <;> cases b <;> rfl
  | some c => cases c <;> cases fault <;> cases permission <;> cases t <;> cases b <;> rfl

theorem result (r : Request) (d : Record π δ) (permission : Bool) (check : Check π) (update : Update δ) :
    execute r d permission check update = (do
      let fault ← (do
        let prev ← if !d.descriptor.fault && permission then
          check d.perms r.address d.level d.ns r.mode r.write else some d.descriptor.fault
        update d.update prev false r.address r.mode r.write false false)
      return {d.descriptor with fault}) := by
  rw [execute,parsed]
  simp only [Option.bind_eq_bind,Option.bind_some,eval_result]

end AslClosure.Ports.Stage.Tail
