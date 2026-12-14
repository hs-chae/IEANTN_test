import AslClosure.TableWalk
import AslClosure.WalkFlags

namespace AslClosure.Ports.Tables
open BinaryLCM BinaryLCM.ASL Offside Reference Stage

noncomputable def historicalOnPage (m : Memory) (a : Address) (access : Memory.Access) (fault : ρ) (faulted : Bool)
    (state : σ) (rest : Service (Update.Frame σ) ρ) := do
  let config ← Entry.startFor access a
  let t ← walk m a access
  let initial ← WalkFlags.historical
  let flags ← WalkFlags.leaf t.accessFlag config.control.updateAp (t.leafWord.getLsbD 51) initial
  Update.runFields fault faulted (WalkFlags.guardValue flags.af) (WalkFlags.guardValue flags.ap) state rest

/-- For every byte on a represented physical leaf, the source control register
disables dirty updates and the physical leaf supplies AF=true. With the original
ASLi local-record initializer these two facts force the historical guard failure. -/
theorem historical_on_page (m : Memory) (k : Page) (a : Address) (page : a.toNat / 4096 = k.number)
    (access : Memory.Access) (fault : ρ) (faulted : Bool) (state : σ) (rest : Service (Update.Frame σ) ρ) :
    historicalOnPage m a access fault faulted state rest = none := by
  have bound : a.toNat < 2^25 := by
    have hi : k.number ≤ 1057 := by cases k <;> decide
    omega
  obtain ⟨t, ht⟩ : ∃ t, walk m a access = some t := ⟨_,reached m k a page access⟩
  have flags := leaf_flags m k a page access
  simp only [ht,Option.map_some,Option.some.injEq,Prod.mk.injEq] at flags
  simp only [historicalOnPage,Entry.start_selected access a Entry.noExtensions bound,ht,
    Option.bind_eq_bind,Option.bind_some,flags.1,Entry.startState,Entry.usual,WalkFlags.local_unset,
    WalkFlags.preserved,WalkFlags.guard_observation,Update.missing_af]

end AslClosure.Ports.Tables
