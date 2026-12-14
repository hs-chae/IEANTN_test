import AslClosure.WorkloadTables
import AslClosure.StageMapped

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

namespace AslClosure.Ports.Pages
open BinaryLCM BinaryLCM.Reference BinaryLCM.ASL.Platform Tables Stage

private theorem current_page {m : Memory} {k : Page} {a : Address} {n : Nat}
    (covered : covers m k a (n+1) = true) : pageAt a = some k := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at covered
  exact covered.1.1

/-- These are the actual descriptors read by the rewritten fetch and store services.
Every one takes the complete source-caller branch after any previous stores. -/
theorem actual_caller (m : Memory) (stores : List Store) :
    let mem := Reference.storeResult (withPages m) stores
    (∀ i : Fin 41, some (Mapped.descriptor mem (site i) 4 .fetch) =
      Caller.run .eac1 mem ⟨site i,.fetch,false,4⟩ (some Tables.corrected) (Mapped.padding (site i))) ∧
    (∀ i : Fin 512, some (Mapped.descriptor mem (slot i) 8 .write) =
      Caller.run .eac1 mem ⟨slot i,.write,true,8⟩ (some Tables.corrected) (Mapped.padding (slot i))) := by
  dsimp only
  obtain ⟨cf,cs⟩ := all_accesses m stores
  constructor
  · intro i
    obtain ⟨_,_,_,_,_,_,cov,_⟩ := (cf i).observed
    exact Mapped.covered _ .code _ _ .fetch (current_page cov) (by simp [Mapped.eligible,cov,(sitePlatform i).2])
  · intro i
    obtain ⟨_,_,_,_,_,_,cov,_⟩ := (cs i).observed
    exact Mapped.covered _ (outputPage i) _ _ .write (current_page cov) (by simp [Mapped.eligible,cov,(slotPlatform i).2])

end AslClosure.Ports.Pages
