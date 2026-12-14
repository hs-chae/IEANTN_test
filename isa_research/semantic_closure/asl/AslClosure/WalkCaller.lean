import AslClosure.WalkEarly
import AslClosure.StagePort
import AslClosure.WorkloadTables

namespace AslClosure.Ports.Stage.Caller
open BinaryLCM BinaryLCM.ASL.Platform BinaryLCM.Reference Tables
set_option maxRecDepth 65000
set_option maxHeartbeats 2500000
attribute [local irreducible] Post.withLocals Envelope.traverse Entry.startFor Loop.oneOrTwo
  Tail.execute Permission.execute Tables.walk updateStatus historicalPhase

def selected (lang : Loop.Language) (k : Page) (a : Address) (mode : Memory.Access) (wr : Bool) (f : WalkFlags.Fields) : Post.Tagged :=
  match lang with
  | .historical => ⟨.inl ⟨.af,3,mode,wr,false,false⟩,f,some false,some false⟩
  | .eac1 => ⟨.inr (Post.expected a mode k.entry f),f,some (k.entry.getLsbD 50),some false⟩

noncomputable def observation (lang : Loop.Language) (m : Memory) (a : Address) (mode : Memory.Access) (wr : Bool)
    (init : Option WalkFlags.Fields) : Option Post.Tagged :=
  (Envelope.traverse Post.withLocals lang m a mode wr init).map Envelope.OutcomeOf.result

theorem observed (lang : Loop.Language) (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (mode : Memory.Access) (wr : Bool) (fields : WalkFlags.Fields) :
    observation lang m a mode wr (some fields) = some (selected lang k a mode wr fields) := by
  have bound : a.toNat < 2^25 := by
    have hi : k.number ≤ 1057 := by cases k <;> decide
    omega
  have entry := Entry.start_selected mode a Entry.noExtensions bound
  have loops := policies m k a page mode
  cases lang with
  | historical =>
    have path := Envelope.traversed Post.withLocals .historical m a mode wr fields Entry.startState (upperState a mode)
      none (selected .historical k a mode wr fields) entry loops.2.1 (Post.tagged_upper a mode wr fields)
    rw [observation,path]
    rfl
  | eac1 =>
    have known : k.entry = codeLeaf ∨ k.entry = lowLeaf ∨ k.entry = highLeaf := by cases k <;> simp [Page.entry]
    have path := Envelope.traversed Post.withLocals .eac1 m a mode wr fields Entry.startState (upperState a mode)
      (some (leafState k a mode)) (selected .eac1 k a mode wr fields) entry loops.1 (Post.tagged_leaf a mode wr _ known fields)
    rw [observation,path]
    rfl

noncomputable def resolve (lang : Loop.Language) (m : Memory) (init : Option WalkFlags.Fields) : Invocation → Option (WalkResult Post.Tagged)
  | .walk "AArch64.TranslationTableWalk" _ true a mode wr false false _ => do
    let out ← observation lang m a mode wr init
    return ⟨out,out.guarded⟩
  | _ => none

theorem phase (lang : Loop.Language) (m : Memory) (k : Page) (r : Request) (page : r.address.toNat / 4096 = k.number)
    (fields : WalkFlags.Fields) :
    historicalPhase r Cache.pe none (resolve lang m (some fields)) =
      some ⟨selected lang k r.address r.mode r.write fields,true,if r.mode == .fetch then some false else none⟩ := by
  have enable : Cache.pe.el1.getLsbD 0 = true := by simp [Cache.pe,Cache.configured,Stage.enable]
  have call : resolve lang m (some fields) (walkArgs branchPlan 0 r) =
      some ⟨selected lang k r.address r.mode r.write fields,some false⟩ := by
    change (do let v ← observation lang m r.address r.mode r.write (some fields)
               pure (⟨v,v.guarded⟩ : WalkResult Post.Tagged)) = _
    rw [observed lang m k _ page]
    cases lang <;> cases k <;> rfl
  rw [historical_phase,enable,applyBranch]
  simp only [ite_true,call,Option.bind_eq_bind,Option.bind_some]
  cases r.mode <;> rfl

/-- The early fault skips the uninitialized permission and address fields.
Allow arbitrary completions for them to check that the stage result is
independent of those unobserved fields. -/
def packet (out : Post.Tagged) (unused : Tail.Record Permission.Bits Unit) : Tail.Record Permission.Bits UpdateFields :=
  let bits := (out.requests.af,out.requests.ap)
  match out.value with
  | .inl _ => ⟨{unused.descriptor with fault := true},unused.perms,unused.level,unused.ns,bits⟩
  | .inr r => ⟨⟨r.address,r.status != .clear,r.attrs.shareable⟩,r.perms,r.level,r.ns,bits⟩

private noncomputable def permission : Tail.Check Permission.Bits := fun bits _ _ _ mode _ =>
  (Permission.execute bits Cache.wxn mode).map (· != .clear)

noncomputable def run (lang : Loop.Language) (m : Memory) (r : Request) (initial : Option WalkFlags.Fields)
    (unused : Tail.Record Permission.Bits Unit) : Option Descriptor := do
  let p ← historicalPhase r Cache.pe none (resolve lang m initial)
  Tail.execute r (packet p.descriptor unused) p.permissionCheck permission updateStatus

private theorem unset_tail (r : Request) (d : Tail.Record π UpdateFields) (t : Bool) (check : Tail.Check π)
    (unset : d.update = (none,none)) : Tail.execute r d t check updateStatus = none := by
  rw [Tail.result,unset]
  by_cases enabled : (!d.descriptor.fault && t) = true <;>
    cases h : check d.perms r.address d.level d.ns r.mode r.write <;>
    simp [enabled,unset_status]

/-- On every address in the three physical mappings, both repeat policies
reach the original update guard with the missing AF boolean. -/
theorem uninitialized_fails (lang : Loop.Language) (m : Memory) (k : Page) (r : Request)
    (page : r.address.toNat / 4096 = k.number) (unused : Tail.Record Permission.Bits Unit) :
    run lang m r WalkFlags.historical unused = none := by
  rw [run,WalkFlags.local_unset,phase lang m k r page]
  apply unset_tail
  cases lang <;> rfl

/-- With only the local initialization repaired the stage propagates the
historical upper descriptor's access-flag fault. -/
theorem initialized_historical (m : Memory) (k : Page) (r : Request) (page : r.address.toNat / 4096 = k.number)
    (unused : Tail.Record Permission.Bits Unit) :
    run .historical m r (some Tables.corrected) unused = some {unused.descriptor with fault := true} := by
  rw [run,phase .historical m k r page]
  change Tail.execute r (packet (selected .historical k r.address r.mode r.write Tables.corrected) unused) true permission updateStatus = _
  rw [Tail.result]
  change (do let f ← updateStatus flatUpdate true false r.address r.mode r.write false false
             pure ({unused.descriptor with fault := f} : Descriptor)) = _
  rw [flat_status]
  rfl

def permitted (k : Page) : Memory.Access → Bool
  | .read => true
  | .write => k != .code
  | .fetch => k == .code

/-- Applying both repairs returns the identity address and exactly the
mapped read/write/fetch permissions for every byte of the three pages. -/
theorem initialized_published (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (mode : Memory.Access) (size : Nat) (unused : Tail.Record Permission.Bits Unit) :
    run .eac1 m ⟨a,mode,mode == .write,size⟩ (some Tables.corrected) unused =
      some ⟨a,!(permitted k mode),false⟩ := by
  let r : Request := ⟨a,mode,mode == .write,size⟩
  let t := Post.expected a mode k.entry Tables.corrected
  have addr := Tables.identity m k a page mode
  rw [Tables.reached m k a page mode] at addr
  change some t.address = some a at addr
  have id := Option.some.inj addr
  have rights := Tables.permissions m k a page mode false mode
  rw [Tables.reached m k a page mode] at rights
  change Permission.execute t.perms false mode =
    some (if permitted k mode then Permission.Fault.clear else .denied (mode == .write)) at rights
  rw [run,phase .eac1 m k r page]
  change Tail.execute r (packet (selected .eac1 k a mode (mode == .write) Tables.corrected) unused) true permission updateStatus = _
  rw [Tail.result]
  change (do let f ← (do let b ← (Permission.execute t.perms Cache.wxn mode).map (fun x : Permission.Fault => x != Permission.Fault.clear)
                         updateStatus flatUpdate b false a mode (mode == Memory.Access.write) false false)
             pure (⟨t.address,f,false⟩ : Descriptor)) = _
  rw [Cache.wxn_clear,rights,id]
  cases h : permitted k mode <;> simp [flat_status]

end AslClosure.Ports.Stage.Caller

namespace AslClosure.Ports.Pages
open BinaryLCM Reference Tables Stage

structure TranslationMatrix (m : Memory) (k : Page) (a : Address) (n : Nat) (mode : Memory.Access)
    (unused : Tail.Record Permission.Bits Unit) : Prop where
  original : Caller.run .historical m ⟨a,mode,mode == .write,n⟩ WalkFlags.historical unused = none
  changedTest : Caller.run .eac1 m ⟨a,mode,mode == .write,n⟩ WalkFlags.historical unused = none
  initialized : Caller.run .historical m ⟨a,mode,mode == .write,n⟩ (some Tables.corrected) unused =
    some {unused.descriptor with fault := true}
  repaired : Caller.run .eac1 m ⟨a,mode,mode == .write,n⟩ (some Tables.corrected) unused =
    some ⟨a,!(Caller.permitted k mode),false⟩

theorem translation_matrix (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (n : Nat) (mode : Memory.Access) (unused : Tail.Record Permission.Bits Unit) :
    TranslationMatrix m k a n mode unused :=
  ⟨Caller.uninitialized_fails .historical m k _ page unused,Caller.uninitialized_fails .eac1 m k _ page unused,
    Caller.initialized_historical m k _ page unused,Caller.initialized_published m k a page mode n unused⟩

private theorem site_number : ∀ i : Fin 41, (site i).toNat / 4096 = Page.code.number := by decide +kernel
private theorem slot_number : ∀ i : Fin 512, (slot i).toNat / 4096 = (outputPage i).number := by decide +kernel

theorem all_translation_modes (m : Memory) (stores : List Store) (unused : Tail.Record Permission.Bits Unit) :
    (∀ i : Fin 41, TranslationMatrix (Reference.storeResult (withPages m) stores) .code (site i) 4 .fetch unused) ∧
    (∀ i : Fin 512, TranslationMatrix (Reference.storeResult (withPages m) stores) (outputPage i) (slot i) 8 .write unused) :=
  ⟨fun i => translation_matrix _ _ _ (site_number i) _ _ unused,
   fun i => translation_matrix _ _ _ (slot_number i) _ _ unused⟩

end AslClosure.Ports.Pages
