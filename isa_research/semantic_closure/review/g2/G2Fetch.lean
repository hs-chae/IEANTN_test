import AslClosure.Machine
import LCMClosure.CheckedDivision

namespace G2Review
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

def FetchAllowed (s : Reference.State) :=
  Platform.aligned s.pc 4 && Platform.fitsPA s.pc 4 && s.mem.accessible .fetch s.pc 4

/-- The actual linked source fetch, including misalignment, translation failure
    and denial of any byte in the four-byte interval. -/
theorem source_fetch (s : Reference.State) :
    AslClosure.memoryFetch s = if FetchAllowed s then some (s.mem.fetch32 s.pc) else none := by
  rw [AslClosure.memoryFetch_original]
  unfold FetchAllowed
  cases a : Platform.aligned s.pc 4 <;> cases p : Platform.fitsPA s.pc 4 <;>
    cases x : s.mem.accessible .fetch s.pc 4
  all_goals first | exact Platform.fetch_eq s a p x | skip
  all_goals rw [Platform.fetch,Platform.memSingleRead_parsed,
    Platform.alignmentFromSource_eq _ _ (by decide),a,Platform.translated_eq,Platform.stage1,p,x]
  all_goals rfl

/-- The XML machine calls the same checked fetch before dispatching the word. -/
theorem source_tick (s : Reference.State) :
    AslClosure.tick s = if FetchAllowed s then
      executeWord Platform.exec (s.mem.fetch32 s.pc) s else none := by
  rw [AslClosure.tick_eq,LanguageReference.tick_eq,Reference.tick_unfold,
    ←AslClosure.memoryFetch_original,source_fetch]
  cases FetchAllowed s <;> rfl

theorem aligned_iff (a : Reference.Address) :
    Platform.aligned a 4 = true ↔ a.toNat % 4 = 0 := by
  simp only [Platform.aligned,beq_iff_eq]
  omega

theorem projected_fetch (s : Cpu) :
    FetchAllowed (Reference.project s) = true ↔ LCMClosure.CheckedDivision.FetchOK s := by
  simp only [FetchAllowed,Bool.and_eq_true,Platform.fitsPA,decide_eq_true_eq,
    aligned_iff,LCMClosure.CheckedDivision.FetchOK]
  change ((s.pc.toNat % 4 = 0 ∧ s.pc.toNat + 4 ≤ 2^48) ∧
    (Reference.projectMemory s.mem).accessible .fetch s.pc 4 = true) ↔ _
  rw [Reference.accessible_fetch_project]
  tauto

#print axioms source_fetch
#print axioms source_tick
end G2Review
