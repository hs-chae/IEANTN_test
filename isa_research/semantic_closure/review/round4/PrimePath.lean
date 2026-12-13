import LCMClosure.StoredCover

namespace RoundFour
open LCMClosure BinaryLCM Arm64

/-- Strip any genuine prefix from a first-return proof of the same deterministic machine. -/
theorem suffix {f : Reference.Tick} {start last returned : Reference.State}
    (pre : Prefix f start last) (ret : Reference.FirstReturn f returned (some start)) :
    Reference.FirstReturn f returned (some last) := by
  induction pre with
  | refl => exact ret
  | next live step tail ih =>
    apply ih
    cases ret with
    | here endpc => exact False.elim (live endpc)
    | step _ _ rest => rwa [step] at rest

private theorem indexed_return (r : Reference.State)
    (buffer : Reference.readback r = FreshA64.Application.expected)
    (i : Fin FreshA64.Application.expected.length) :
    (r.mem.read64 (slot i.val)).toNat = FreshA64.Application.expected[i.val] := by
  have good : i.val < (Reference.readback r).length := by rw [buffer]; exact i.isLt
  have eq := congrArg (fun l : List Nat => l[i.val]?) buffer
  rw [List.getElem?_eq_getElem good,List.getElem?_eq_getElem i.isLt] at eq
  have one := Option.some.inj eq
  simpa [Reference.readback] using one

/-- One common first return witnesses all 454 writes. The returned word equals
    the same indexed, actual store successor's word, regardless of its range. -/
theorem all_issued_returned (p : CpuProgram Unit Unit) (a : Reference.State)
    (valid : Reference.ValidEntry a) :
    ∃ returned, Reference.FirstReturn NativeStore.tick returned (some a) ∧
      ∀ i : Fin FreshA64.Application.expected.length, ∃ before after : Reference.State,
        Prefix NativeStore.tick a before ∧ before.pc = 0x400088 ∧ NativeStore.tick before = some after ∧
        (NativeStore.result before).history = [.inl (HOLBridge.SiteMemory.access false (slot i.val))] ∧
        Reference.FirstReturn NativeStore.tick returned (some after) ∧
        after.mem.read64 (slot i.val) = returned.mem.read64 (slot i.val) ∧
        (returned.mem.read64 (slot i.val)).toNat = FreshA64.Application.expected[i.val] := by
  obtain ⟨r,ret,buffer,_⟩ := NativeStore.caller p a valid
  refine ⟨r,ret,?_⟩
  intro i
  obtain ⟨b,c,pre,pc,_,_,_,_,edge,_,_,event,_,word⟩ := NativeStore.each_write p a valid i
  have tail := suffix pre ret
  have fromAfter : Reference.FirstReturn NativeStore.tick r (some c) := by
    apply suffix (start := b) (.next (by rw [pc]; decide) edge (.refl c)) tail
  have same := indexed_return r buffer i
  refine ⟨b,c,pre,pc,edge,event,fromAfter,?_,same⟩
  rw [word,←same,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- The local native event cannot itself be the next selected native graph's
    initial history: the current application always seeds that graph with []. -/
theorem no_native_history_join (a b : Reference.State) :
    (NativeStore.result a).history ≠ (NativeStore.entry b).history := by
  have edge := NativeStore.result_native a
  unfold NativeStore.entry at edge
  have eq := (HOLBridge.SiteMemory.graph_iff false (Reference.realize a)
    ([] : HOLBridge.SiteMemory.History Unit) _).mp edge
  rw [eq]
  exact List.cons_ne_nil _ _

#print axioms no_native_history_join
#print axioms all_issued_returned
end RoundFour
