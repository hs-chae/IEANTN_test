import AslClosure.StageBranch
import AslClosure.StageTail
import AslClosure.StageAccess
import AslClosure.DescriptorUpdate
import ASL.PlatformTranslation

namespace AslClosure.Ports.Stage
open BinaryLCM.Reference BinaryLCM.ASL BinaryLCM.ASL.Platform
set_option maxRecDepth 50000
set_option maxHeartbeats 14000000

/-- The inherited flat identity/range projection supplies the walk result.
Permission is a separate source operation after this call. -/
private def flatWalk : Invocation → Option (WalkResult Descriptor)
  | .walk "AArch64.TranslationTableWalk" _ true a _ _ false false n =>
      some ⟨⟨a,!(fitsPA a n),false⟩,some false⟩
  | _ => none

private def unusedUpdate : Offside.Service (Update.Frame Unit) Bool where
  condition _ _ := none
  «matches» _ _ _ := none
  atom _ _ := none

abbrev UpdateFields := Option Bool × Option Bool

/-- The flat stage-one port selects initialized clear AF/AP requests. The
historical local-record initializer can also leave both fields absent. -/
def flatUpdate : UpdateFields := (some false,some false)

private def updateStatus : Tail.Update UpdateFields := fun bits fault _ _ _ _ _ _ =>
  (Update.runFields fault fault bits.1 bits.2 () unusedUpdate).map Prod.snd

private theorem flat_status (f : Bool) (s : Bool) (a : Address) (m : Memory.Access) (w t h : Bool) :
    updateStatus flatUpdate f s a m w t h = some f :=
  congrArg (Option.map Prod.snd) (Update.no_update f f () unusedUpdate)

theorem unset_status (f : Bool) (s : Bool) (a : Address) (m : Memory.Access) (w t h : Bool) :
    updateStatus (none,none) f s a m w t h = none :=
  congrArg (Option.map Prod.snd) (Update.missing_af f f none () unusedUpdate)

private def finish (m : Memory) (r : Request) (p : Phase Descriptor) (bits : UpdateFields) : Option Descriptor :=
  let d : Tail.Record Unit UpdateFields := ⟨p.descriptor,(),3,true,bits⟩
  Tail.execute r d p.permissionCheck
    (fun _ a _ _ kind _ => some (!(Permission.region m kind a r.size))) updateStatus

private theorem finish_flat (m : Memory) (r : Request) (d : Descriptor) (gp : Option Bool) :
    finish m r ⟨d,true,gp⟩ flatUpdate =
      some {d with fault := d.fault || !(m.accessible r.mode r.address r.size)} := by
  rw [finish,Tail.result]
  simp only [Permission.region_eq,flat_status]
  cases d with
  | mk a f s => cases f <;> rfl

theorem finish_unset (m : Memory) (r : Request) (d : Descriptor) (gp : Option Bool) :
    finish m r ⟨d,true,gp⟩ (none,none) = none := by
  rw [finish,Tail.result]
  simp only [unset_status]
  cases d with
  | mk a f s => cases f <;> rfl

private theorem flat_phase (a : Address) (n : Nat) (kind : Memory.Access) :
    historicalPhase (⟨a,kind,kind == .write,n⟩ : Request) (enable userBanks) none flatWalk =
      some ⟨⟨a,!(fitsPA a n),false⟩,true,if kind == .fetch then some false else none⟩ := by
  rw [historical_phase]
  have h : (enable userBanks).el1.getLsbD 0 = true := by simp [enable]
  rw [h]
  cases kind <;> rfl

noncomputable def descriptor (m : Memory) (a : Address) (n : Nat) (kind : Memory.Access) : Descriptor :=
  let r : Request := ⟨a,kind,kind == .write,n⟩
  ((historicalPhase r (enable userBanks) none flatWalk).bind (fun p => finish m r p flatUpdate)).getD ⟨a,true,false⟩

theorem descriptor_eq : descriptor = stage1 := by
  funext m a n kind
  simp only [descriptor,flat_phase,Option.bind_some,finish_flat,Option.getD_some]
  simp [stage1]

end AslClosure.Ports.Stage
