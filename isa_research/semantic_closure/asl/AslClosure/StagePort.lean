import AslClosure.StageBranch
import AslClosure.StageTail
import AslClosure.PageView
import AslClosure.DescriptorUpdate
import AslClosure.CacheAttribute
import ASL.PlatformTranslation

namespace AslClosure.Ports.Stage
open BinaryLCM.Reference BinaryLCM.ASL BinaryLCM.ASL.Platform
set_option maxRecDepth 50000
set_option maxHeartbeats 14000000

/-- Use the caller's three-page physical table image on matching mapped input
cells. The explicit legacy interface remains available for other byte maps. -/
private noncomputable def resolveWalk (m : Memory) : Invocation → Option (WalkResult Tables.View)
  | .walk "AArch64.TranslationTableWalk" _ true a kind _ false false _ => do
      let v ← Tables.inspect m a kind
      return ⟨v,some v.guarded⟩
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

attribute [local irreducible] Cache.decodeFor Tables.attrFields Tables.check Tail.execute

private noncomputable def checkedTail (m : Memory) (r : Request) (p : Phase Tables.View) (bits : UpdateFields)
    (shareable : Bool) : Option Descriptor :=
  let v := p.descriptor
  let d : Tail.Record Unit UpdateFields := ⟨⟨v.address,!(fitsPA r.address r.size),shareable⟩,(),3,true,bits⟩
  Tail.execute r d p.permissionCheck
    (fun _ a _ _ kind _ => some (!(Tables.check v m a r.size kind))) updateStatus

private theorem checked_flat (m : Memory) (r : Request) (v : Tables.View) (h : Tables.Summary m r.address v)
    (gp : Option Bool) :
    checkedTail m r ⟨v,true,gp⟩ flatUpdate false = some (stage1 m r.address r.size r.mode) := by
  rw [checkedTail,Tail.result]
  simp only [h.grants,h.address,flat_status]
  cases hf : fitsPA r.address r.size <;> cases ha : m.accessible r.mode r.address r.size <;> simp [stage1,hf,ha]

private theorem checked_unset (m : Memory) (r : Request) (v : Tables.View) (gp : Option Bool) (shareable : Bool) :
    checkedTail m r ⟨v,true,gp⟩ (none,none) shareable = none := by
  rw [checkedTail,Tail.result]
  simp only [unset_status]
  cases h : fitsPA r.address r.size <;> rfl

private noncomputable def finish (m : Memory) (r : Request) (p : Phase Tables.View) (bits : UpdateFields) :
    Option Descriptor := do
  let (index,sh) ← Tables.attrFields p.descriptor.leafWord
  let attrs ← Cache.decodeFor Cache.pe Cache.mairBanks r.mode index sh
  if attrs.normal then checkedTail m r p bits attrs.shareable else none

private theorem finish_flat (m : Memory) (r : Request) (v : Tables.View) (h : Tables.Summary m r.address v)
    (gp : Option Bool) :
    finish m r ⟨v,true,gp⟩ flatUpdate = some (stage1 m r.address r.size r.mode) := by
  have result : Cache.decodeFor Cache.pe Cache.mairBanks r.mode 0 0 = some (Cache.expected false) :=
    Cache.realized _ _
  simp only [finish,h.attrs,Option.bind_eq_bind,Option.bind_some,result,Cache.expected,ite_true]
  exact checked_flat m r v h gp

theorem finish_unset (m : Memory) (r : Request) (v : Tables.View) (gp : Option Bool) :
    finish m r ⟨v,true,gp⟩ (none,none) = none := by
  unfold finish
  cases h : Tables.attrFields v.leafWord with
  | none => rfl
  | some values =>
    obtain ⟨i,sh⟩ := values
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases hd : Cache.decodeFor Cache.pe Cache.mairBanks r.mode i sh with
    | none => rfl
    | some attrs => simp only [Option.bind_some,checked_unset,ite_self]

private theorem resolved_phase (m : Memory) (a : Address) (n : Nat) (kind : Memory.Access)
    (v : Tables.View) (hv : Tables.inspect m a kind = some v) :
    historicalPhase (⟨a,kind,kind == .write,n⟩ : Request) Cache.pe none (resolveWalk m) =
      some ⟨v,true,if kind == .fetch then some v.guarded else none⟩ := by
  rw [historical_phase]
  have h : Cache.pe.el1.getLsbD 0 = true := by simp [Cache.pe,Cache.configured,enable]
  rw [h,applyBranch]
  have call : resolveWalk m (walkArgs branchPlan 0 ⟨a,kind,kind == .write,n⟩) = some ⟨v,some v.guarded⟩ := by
    change (do let x ← Tables.inspect m a kind; pure (⟨x,some x.guarded⟩ : WalkResult Tables.View)) = _
    rw [hv]
    rfl
  simp only [ite_true,call,Option.bind_eq_bind,Option.bind_some]
  cases kind <;> rfl

noncomputable def descriptor (m : Memory) (a : Address) (n : Nat) (kind : Memory.Access) : Descriptor :=
  let r : Request := ⟨a,kind,kind == .write,n⟩
  ((historicalPhase r Cache.pe none (resolveWalk m)).bind (fun p => finish m r p flatUpdate)).getD ⟨a,true,false⟩

theorem descriptor_eq : descriptor = stage1 := by
  funext m a n kind
  obtain ⟨v,hv,summary⟩ := Tables.selected m a kind
  simp only [descriptor,resolved_phase m a n kind v hv,Option.bind_some,finish_flat m ⟨a,kind,kind == .write,n⟩ v summary,Option.getD_some]

end AslClosure.Ports.Stage
