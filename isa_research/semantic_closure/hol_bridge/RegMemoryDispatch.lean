import RegMemoryComparison

namespace HOLBridge.Physical.RegMemory
open Arm64 HOLBridge.StatePorts
open HOLBridge.FamilyMemory (byte bytesAt rowWord ready)
open HOLBridge.RegisterOffset (address allowed)

/-- Raw little-endian instruction fetch from the total byte image of the
    original HOL architecture, including wraparound at the top address. -/
def fetchWord (a : Arch) : BitVec 32 :=
  a.bytes (a.pc+3#64) ++ a.bytes (a.pc+2#64) ++ a.bytes (a.pc+1#64) ++ a.bytes a.pc

theorem fetchWord_iff (a : Arch) (raw : BitVec 32) : fetchWord a=raw ↔ bytesAt a raw := by
  constructor
  · rintro rfl
    simp only [fetchWord,bytesAt,byte]
    bv_normalize
  · rintro ⟨h0,h1,h2,h3⟩
    unfold fetchWord
    rw [h0,h1,h2,h3]
    unfold byte
    bv_normalize

/-- One relation for the whole register-offset cell, recovered by reading the
    instruction from the initial memory and dispatching to its checked syntax. -/
def rowStep (s t : State) : Prop :=
  let raw := fetchWord s.arch
  raw &&& 0xbfa0ec00#32=0xb8206800#32 ∧
    sourceStep (raw.getLsbD 30) (raw.getLsbD 22) ((raw.extractLsb' 12 1).getLsbD 0)
      (raw.extractLsb' 5 5) (raw.extractLsb' 16 5) (raw.extractLsb' 0 5) s t

/-- The single fetched relation satisfies all eight imported source roots at once. -/
theorem all_source_roots (w b k : Bool) : interpret (original w b k) rowStep := by
  apply (exact_original ..).mpr
  intro n m d s t img
  obtain ⟨wide,load,base,idx,dest,shift⟩ := FamilyMemory.row_fields w b n m d (scale k)
  have bit : (scale k).getLsbD 0=k := by cases k <;> rfl
  simp only [rowStep,(fetchWord_iff ..).mpr img,FamilyMemory.row_fixed,
    wide,load,base,idx,dest,shift,bit]
  exact and_iff_right trivial

theorem raw_comparison_iff [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (mask : fetchWord s.arch &&& 0xbfa0ec00#32=0xb8206800#32) :
    let raw := fetchWord s.arch
    let w := raw.getLsbD 30
    let b := raw.getLsbD 22
    let k := (raw.extractLsb' 12 1).getLsbD 0
    let n := raw.extractLsb' 5 5
    let m := raw.extractLsb' 16 5
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
      (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
      allowed w b y (address w k s.arch n m)=true else y.status≠.Running := by
  let raw := fetchWord s.arch
  let f := raw.extractLsb' 12 1
  have restore (x : BitVec 1) : scale (x.getLsbD 0)=x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain rfl : i=0 := by omega
    cases bit : x.getLsbD 0 <;> rfl
  apply original_comparison_iff _ _ _ rowStep (all_source_roots ..) p s y _ _ (raw.extractLsb' 0 5) rel
  apply (fetchWord_iff ..).mp
  change raw=rowWord _ _ _ _ _ (scale (f.getLsbD 0))
  rw [restore]
  exact (FamilyMemory.row_complete raw).mp mask

#print axioms all_source_roots
#print axioms raw_comparison_iff
end HOLBridge.Physical.RegMemory
