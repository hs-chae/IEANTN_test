import AddressingComparison

namespace HOLBridge.Physical.Addressing
open Arm64 HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt)
open RegMemory (fetchWord fetchWord_iff)

def missing (r : BitVec 32) : Bool := match RegisterPartition.rawSlot r with
  | .missing _ => true | _ => false

private instance (r : BitVec 32) : Decidable (UnscaledRow.outside r) :=
  inferInstanceAs (Decidable (r &&& 0xbfa00c00#32=0xb8800000#32))

def unsupported (r : BitVec 32) : Bool := match locate r with
  | .writeback => decide (WritebackPartition.outside r)
  | .unscaled => decide (UnscaledRow.outside r)
  | .reg => missing r
  | .reservedImm | .reservedReg => true
  | .atomic => false

theorem outside_stuck (R : State → State → Prop) (org : originals R) (s t : State)
    (eff : effective (fetchWord s.arch)) (no : unsupported (fetchWord s.arch)=true) : ¬R s t := by
  let r := fetchWord s.arch
  change unsupported r=true at no
  have img : bytesAt s.arch r := (fetchWord_iff ..).mp rfl
  have on (q : Mode) (tag : locate r=q) := (identified q r).mpr ⟨eff.1,tag⟩
  unfold unsupported at no
  cases tag : locate r with
  | writeback =>
    rw [tag] at no
    exact (WBOutside.exact_original ..).mp org.1.2.2 r s t ⟨of_decide_eq_true no,img⟩
  | unscaled =>
    rw [tag] at no
    exact (UnscaledRow.outside_iff ..).mp org.2.1.2 r s t ⟨of_decide_eq_true no,img⟩
  | reg =>
    rw [tag] at no
    let k := Unscaled.kind r
    let o := r.extractLsb' 13 3
    let sh := r.extractLsb' 12 1
    have rep := (RegisterGrid.complete r).mp (on .reg tag)
    cases sl : RegisterPartition.rawSlot r with
    | narrow key => simp [missing,sl] at no
    | wide w b => simp [missing,sl] at no
    | missing g =>
      have found : RegisterPartition.slot k o sh=.missing g := sl
      have sub := (RegisterPartition.gap_fields k g o sh).mp found
      have mask := (RegisterPartition.mask_word g k o sh (r.extractLsb' 5 5) (r.extractLsb' 16 5) (r.extractLsb' 0 5)).mpr sub
      exact (RegisterPartition.rejected_original ..).mp (org.2.2.1.2.2 g) r s t ⟨rep ▸ mask,img⟩
  | reservedImm => exact (ReservedMemory.exact_original ..).mp (org.2.2.2 false) r s t ⟨on .reservedImm tag,img⟩
  | reservedReg => exact (ReservedMemory.exact_original ..).mp (org.2.2.2 true) r s t ⟨on .reservedReg tag,img⟩
  | atomic => simp [tag] at no

theorem outside_comparison [VmMeta Meta] (R : State → State → Prop) (org : originals R) (p : CpuProgram O Meta)
    (s : State) (y : CpuState O Meta) (rel : Related s y) (eff : effective (fetchWord s.arch))
    (no : unsupported (fetchWord s.arch)=true) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      y.status≠.Running := by
  let r := fetchWord s.arch
  change unsupported r=true at no
  rw [comparison R org p s y rel eff]
  change agree r s.arch y ↔ _
  unfold agree unsupported at *
  cases tag : locate r with
  | writeback =>
    rw [tag] at no
    simp only [WritebackPartition.agree,ite_eq_left (of_decide_eq_true no)]
  | unscaled =>
    rw [tag] at no
    have ar : Unscaled.domain r := (identified .unscaled r).mpr ⟨eff.1,tag⟩
    have rep := (Unscaled.complete r).mp ar
    have out : UnscaledRow.outside r := of_decide_eq_true no
    have bad := (UnscaledRow.outside_word (Unscaled.kind r) _ _ _).mp (rep ▸ out)
    cases k : Unscaled.kind r with
    | narrow h sg b => rw [k] at bad; contradiction
    | wide w b => rw [k] at bad; contradiction
    | outside w b => rfl
  | reg =>
    rw [tag] at no
    unfold RegisterPartition.agree
    cases sl : RegisterPartition.rawSlot r with
    | narrow key => simp [missing,sl] at no
    | wide w b => simp [missing,sl] at no
    | missing g => rfl
  | reservedImm | reservedReg => rfl
  | atomic => simp [tag] at no

#print axioms outside_stuck
#print axioms outside_comparison
end HOLBridge.Physical.Addressing
