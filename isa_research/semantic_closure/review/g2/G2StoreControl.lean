import G2Complete
import G2Count
import G2Controls

namespace G2Review
open Arm64 BinaryLCM BinaryLCM.Reference BinaryLCM.ASL LCMClosure

/-- Disabling the independent data-alignment check creates an additional
    successful write precisely witnessed here; the selected Arm PE has A=1. -/
theorem relaxed_difference (s : Cpu) (x : FreshA64.State) (rel : ArchitecturalEq (FreshTransfer.project s) x)
    (raw : s.mem.read32 s.pc = loadedWord 34) (fetch : CheckedDivision.FetchOK s)
    (unaligned : (target s).toNat % 8 ≠ 0) (pa : (target s).toNat+8 ≤ 2^48)
    (write : s.mem.canWrite (target s) 8 = true) :
    AslClosure.tick (Reference.project s) = none ∧
      FreshA64.stepIn (translatedMap s.mem false) x = some (FreshA64.exec (FreshTransfer.freshInstr 34) x) := by
  have refusal := (checked_store s x rel raw).1
  have no : ¬(CheckedDivision.FetchOK s ∧ DataOK s) := fun h => unaligned h.2.1
  have allowed := Store.checked_step s x rel false 4 0 11 1
    (show s.mem.read32 s.pc = Store.word 4 0 11 1 from raw)
  exact ⟨refusal.trans (ite_eq_right no),
    allowed.trans (ite_eq_left ⟨fetch.1,fetch.2.1,fetch.2.2,by decide,.inl rfl,pa,write⟩)⟩

/-- An explicit fetched STR with mapped, non-executable, writable data at
    0x1001. PC is aligned; all eight destination bytes are in range. -/
def unalignedWrite : Cpu :=
  let src := install (Reference.project BinaryLCM.initialCpu) 0 (loadedWord 34)
  Reference.realize {src with
    x := fun k => if k = 4 then 0x1001 else 0
    mem := {src.mem with protection := fun a =>
      if a.toNat < 4 then some ⟨true,false,true⟩ else some ⟨true,true,false⟩}}

theorem unaligned_witness :
    AslClosure.tick (Reference.project unalignedWrite) = none ∧
      FreshA64.stepIn (translatedMap unalignedWrite.mem false) (FreshTransfer.project unalignedWrite) =
        some (FreshA64.exec (FreshTransfer.freshInstr 34) (FreshTransfer.project unalignedWrite)) := by
  apply relaxed_difference unalignedWrite _ (ArchitecturalEq.refl _)
  all_goals decide +kernel

/-- A post-state observer cannot recover even the distinction between a
    fetch-alignment rejection and a denied fourth instruction byte from none. -/
theorem no_fault_classifier (a : Reference.State) :
    ¬ ∃ classify : Option Reference.State → Bool,
      classify (AslClosure.tick (trialFixture a 1 none)) = true ∧
      classify (AslClosure.tick (trialFixture a 0xfffffffffffc (some 3))) = false := by
  rintro ⟨classify,misaligned,denied⟩
  have first := (only_alignment_fails a).2.2.1
  have fourth := (every_denied_byte a 3).1
  rw [first] at misaligned
  change classify (AslClosure.tick (trialFixture a 0xfffffffffffc#64 (some 3))) = false at denied
  change AslClosure.tick (trialFixture a 0xfffffffffffc#64 (some 3)) = none at fourth
  rw [fourth] at denied
  exact Bool.noConfusion (misaligned.symm.trans denied)

#print axioms no_fault_classifier
#print axioms unaligned_witness
end G2Review
