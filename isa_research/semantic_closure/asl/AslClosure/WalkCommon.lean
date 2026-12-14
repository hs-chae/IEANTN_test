import AslClosure.WalkLow
import AslClosure.WalkRegime

namespace AslClosure.Ports.Tables.Entry
open BinaryLCM BinaryLCM.ASL Offside Reference
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

structure Common where
  ps : BitVec 3
  reverse : Bool
  secure : Bool
  singlePriv : Bool
  updateAf : Bool
  updateAp : Bool
  deriving DecidableEq,Repr

private structure CommonFrame where
  ps : Option (BitVec 3) := none
  reverse : Option Bool := none
  secure : Option Bool := none
  single : Option Bool := none
  af : Option Bool := none
  ap : Option Bool := none

private def commonSvc (c : Control) (ext : Features) (ee secure : Option Bool) : Service CommonFrame Unit where
  condition _ _ := none
  «matches» _ _ _ := none
  atom ts f := do
    match ts with
    | ["ps","=","TCR_EL1.IPS"] => return .next {f with ps := some c.ips}
    | ["reversedescriptors","=","SCTLR_EL1.EE","=","=","'1'"] => return .next {f with reverse := some (← ee)}
    | ["lookupsecure","=","IsSecure","(",")"] => return .next {f with secure := some (← secure)}
    | ["singlepriv","=","FALSE"] => return .next {f with single := some false}
    | ["update_AF","=","HaveAccessFlagUpdateExt","(",")","&","&","TCR_EL1.HA","=","=","'1'"] =>
      return .next {f with af := some (ext.af && c.ha)}
    | ["update_AP","=","HaveDirtyBitModifierExt","(",")","&","&","update_AF","&","&","TCR_EL1.HD","=","=","'1'"] =>
      return .next {f with ap := some (ext.dbm && (← f.af) && c.hd)}
    | _ => none

noncomputable def commonEntry (c : Control) (ext : Features) : Option Common := do
  let p ← path .common
  let .next f ← p.run (commonSvc c ext (readField Cache.pe 1 "EE") Regime.secure) {} | none
  return ⟨← f.ps,← f.reverse,← f.secure,← f.single,← f.af,← f.ap⟩

theorem table_little : readField Cache.pe 1 "EE" = some false := by rw [kernel_field]; rfl

def usual : Common := ⟨5,false,false,false,false,false⟩

theorem common_selected (ext : Features) : commonEntry settings ext = some usual := by
  rw [commonEntry,parsed,Regime.secure_value,table_little]
  obtain ⟨va,small,e0pd,hpd,af,dbm⟩ := ext
  cases af <;> cases dbm <;> rfl

end AslClosure.Ports.Tables.Entry
