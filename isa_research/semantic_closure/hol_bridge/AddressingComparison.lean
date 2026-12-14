import AddressingPartition

namespace HOLBridge.Physical.Addressing
open Arm64 HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt acceptMask)
open RegMemory (fetchWord fetchWord_iff)
set_option maxRecDepth 64000
set_option maxHeartbeats 3000000

def relation : Mode → State → State → Prop
  | .writeback => WritebackPartition.rowStep
  | .unscaled => UnscaledRow.rowStep
  | .reg => RegisterPartition.rowStep
  | _ => fun _ _ => False

def rowStep (s t : State) := relation (locate (fetchWord s.arch)) s t

theorem at_mode (q : Mode) (s t : State) (ar : area q (fetchWord s.arch)) :
    rowStep s t ↔ relation q s t := by rw [rowStep,((identified q _).mp ar).2]

def originals (R : State → State → Prop) := WritebackPartition.original R ∧ UnscaledRow.originals R ∧
    RegisterPartition.originals R ∧ ∀ b, interpret (ReservedMemory.original b) R

theorem all_roots : originals rowStep := by
  refine ⟨⟨fun pre w b => (WB.exact_original ..).mpr ?_,fun pre h sg b => (NWB.exact_original ..).mpr ?_,
    (WBOutside.exact_original ..).mpr ?_⟩,
    ⟨fun a => (UnscaledRow.exact_original ..).mpr ?_,(UnscaledRow.outside_iff ..).mpr ?_⟩,
    ⟨fun key => (RegisterNarrow.exact_original ..).mpr ?_,fun w b sh => (RegMemory.exact_original ..).mpr ?_,
      fun g => (RegisterPartition.rejected_original ..).mpr ?_⟩,
    fun b => (ReservedMemory.exact_original ..).mpr ?_⟩
  · intro n i d s t img
    have mask := Writeback.fixed pre w b n i d
    have ar := (WritebackPartition.split _).1.mpr (Or.inr (Or.inl mask))
    exact (at_mode .writeback s t ((fetchWord_iff ..).mpr img ▸ ar)).trans
      ((WB.exact_original ..).mp (WritebackPartition.all_roots.1 ..) n i d s t img)
  · intro n i d s t img
    have mask := NarrowWriteback.fixed pre h sg b n i d
    have ar := (WritebackPartition.split _).1.mpr (Or.inl mask)
    exact (at_mode .writeback s t ((fetchWord_iff ..).mpr img ▸ ar)).trans
      ((NWB.exact_original ..).mp (WritebackPartition.all_roots.2.1 ..) n i d s t img)
  · intro r s t img st
    have ar := (WritebackPartition.split _).1.mpr (Or.inr (Or.inr img.1))
    have source := (at_mode .writeback s t ((fetchWord_iff ..).mpr img.2 ▸ ar)).mp st
    exact (WBOutside.exact_original ..).mp WritebackPartition.all_roots.2.2 r s t img source
  · intro n i d s t img
    have ar := Unscaled.fixed (UnscaledRow.code a) n i d
    exact (at_mode .unscaled s t ((fetchWord_iff ..).mpr img ▸ ar)).trans
      ((UnscaledRow.exact_original ..).mp (UnscaledRow.all_roots.1 a) n i d s t img)
  · intro r s t img st
    have ar : Unscaled.domain r := beq_iff_eq.mp (acceptMask r _ _ _ _ img.1 (by decide) (by decide))
    have source := (at_mode .unscaled s t ((fetchWord_iff ..).mpr img.2 ▸ ar)).mp st
    exact (UnscaledRow.outside_iff ..).mp UnscaledRow.all_roots.2 r s t img source
  · intro n m d s t img
    let x := RegisterNarrow.leaf key
    have ar := RegisterGrid.fixed x.kind x.option x.scaled n m d
    exact (at_mode .reg s t ((fetchWord_iff ..).mpr img ▸ ar)).trans
      ((RegisterNarrow.exact_original ..).mp (RegisterPartition.all_roots.1 key) n m d s t img)
  · intro n m d s t img
    have ar := RegisterGrid.fixed (.wide w b) 3#3 (RegMemory.scale sh) n m d
    rw [RegisterPartition.wide_word] at ar
    exact (at_mode .reg s t ((fetchWord_iff ..).mpr img ▸ ar)).trans
      ((RegMemory.exact_original ..).mp (RegisterPartition.all_roots.2.1 ..) n m d s t img)
  · intro r s t img st
    have ar : RegisterGrid.domain r := beq_iff_eq.mp
      (acceptMask r _ _ _ _ img.1 (by cases g <;> decide +kernel) (by cases g <;> decide +kernel))
    have source := (at_mode .reg s t ((fetchWord_iff ..).mpr img.2 ▸ ar)).mp st
    exact (RegisterPartition.rejected_original ..).mp (RegisterPartition.all_roots.2.2 g) r s t img source
  · intro r s t img st
    cases b
    · exact (at_mode .reservedImm s t ((fetchWord_iff ..).mpr img.2 ▸ img.1)).mp st
    · exact (at_mode .reservedReg s t ((fetchWord_iff ..).mpr img.2 ▸ img.1)).mp st

def agree [VmMeta Meta] (r : BitVec 32) (a : Arch) (y : CpuState O Meta) : Prop := match locate r with
  | .writeback => WritebackPartition.agree r y
  | .unscaled => UnscaledRow.agree (Unscaled.kind r) (r.extractLsb' 5 5) (r.extractLsb' 12 9) y
  | .reg => RegisterPartition.agree r a y
  | _ => y.status≠.Running

/-- Every original native relation satisfying the 99 typed whole formulas has precisely
    this bidirectional comparison, on each byte-fetched entry of the effective DM selector. -/
theorem comparison [VmMeta Meta] (R : State → State → Prop) (org : originals R) (p : CpuProgram O Meta)
    (s : State) (y : CpuState O Meta) (rel : Related s y) (eff : effective (fetchWord s.arch)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      agree (fetchWord s.arch) s.arch y := by
  let r := fetchWord s.arch
  change _ ↔ agree r s.arch y
  have info := (effective_iff r).mp eff
  have on (q : Mode) (hq : locate r=q) := (identified q r).mpr ⟨info.1,hq⟩
  unfold agree
  cases tag : locate r with
  | writeback => exact WritebackPartition.comparison R org.1 p s y rel (on .writeback tag)
  | unscaled => exact UnscaledRow.comparison R org.2.1 p s y rel (on .unscaled tag)
  | reg => exact RegisterPartition.comparison R org.2.2.1 p s y rel (on .reg tag)
  | reservedImm => exact ReservedMemory.comparison false R (org.2.2.2 false) p s y rel (on .reservedImm tag)
  | reservedReg => exact ReservedMemory.comparison true R (org.2.2.2 true) p s y rel (on .reservedReg tag)
  | atomic => exact False.elim (info.2.1 tag)

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (eff : effective (fetchWord s.arch)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
      agree (fetchWord s.arch) s.arch y := comparison rowStep all_roots p s y rel eff

#print axioms all_roots
#print axioms comparison
#print axioms fetched_comparison
end HOLBridge.Physical.Addressing
