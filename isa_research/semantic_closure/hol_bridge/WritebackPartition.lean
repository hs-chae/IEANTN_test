import NarrowWritebackComparison
import WritebackComparison
import WritebackOutsideComparison

namespace HOLBridge.Physical.WritebackPartition
open Arm64 HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt ready)
open RegMemory (fetchWord fetchWord_iff)

abbrev domain (r : BitVec 32) := r &&& 0x3f200400#32=0x38000400#32
abbrev small := NarrowWriteback.domain
abbrev large := Writeback.domain
abbrev outside := WritebackOutside.domain

private theorem high_masks : ∀ x : BitVec 11,
    (x &&& 505=448 ↔ x &&& 1529=448 ∨ x &&& 1533=1472 ∨ x &&& 1533=1476) ∧
    ¬(x &&& 1529=448 ∧ x &&& 1533=1472) ∧ ¬(x &&& 1529=448 ∧ x &&& 1533=1476) ∧
    ¬(x &&& 1533=1472 ∧ x &&& 1533=1476) := by decide +kernel

private theorem append_eq {x z : BitVec m} {y t : BitVec n} : x++y=z++t ↔ x=z ∧ y=t := by
  constructor
  · intro eqn
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' n m) eqn,
      by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 n) eqn⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem split (r : BitVec 32) : (domain r ↔ small r ∨ large r ∨ outside r) ∧
    ¬(small r ∧ large r) ∧ ¬(small r ∧ outside r) ∧ ¬(large r ∧ outside r) := by
  let x := r.extractLsb' 21 11
  let y := r.extractLsb' 0 21
  have rep : r=x++y := by dsimp [x,y]; bv_normalize
  let test (m v : BitVec 11) := (x++y) &&& (m++1024#21)=v++1024#21
  have atTop (m v : BitVec 11) : test m v ↔ x &&& m=v ∧ y &&& 1024#21=1024#21 := by
    simp only [test,BitVec.and_append,@append_eq 11 21]
  rw [rep]
  change (test 505 448 ↔ test 1529 448 ∨ test 1533 1472 ∨ test 1533 1476) ∧
    ¬(test 1529 448 ∧ test 1533 1472) ∧ ¬(test 1529 448 ∧ test 1533 1476) ∧ ¬(test 1533 1472 ∧ test 1533 1476)
  simp only [atTop]
  by_cases lo : y &&& 1024#21=1024#21
  · simpa only [lo,and_true] using high_masks x
  · simp [lo]

def original (R : State → State → Prop) :=
  (∀ pre w b, interpret (WB.original pre w b) R) ∧
  (∀ pre h sg b, interpret (NWB.original pre h sg b) R) ∧ interpret outsideWB R

def rowStep (s t : State) : Prop :=
  let r := fetchWord s.arch
  (small r ∧ NWB.rowStep s t) ∨ (large r ∧ WB.rowStep s t)

private theorem small_iff (s t : State) (yes : small (fetchWord s.arch)) :
    rowStep s t ↔ NWB.rowStep s t := by
  have no : ¬large (fetchWord s.arch) := fun l => (split _).2.1 ⟨yes,l⟩
  constructor
  · rintro (⟨_,t⟩|⟨bad,_⟩)
    · exact t
    · exact False.elim (no bad)
  · exact fun st => Or.inl ⟨yes,st⟩
private theorem large_iff (s t : State) (yes : large (fetchWord s.arch)) :
    rowStep s t ↔ WB.rowStep s t := by
  have no : ¬small (fetchWord s.arch) := fun a => (split _).2.1 ⟨a,yes⟩
  constructor
  · rintro (⟨bad,_⟩|⟨_,t⟩)
    · exact False.elim (no bad)
    · exact t
  · exact fun st => Or.inr ⟨yes,st⟩
private theorem outside_iff (s t : State) (yes : outside (fetchWord s.arch)) :
    ¬rowStep s t := by
  have a : ¬small (fetchWord s.arch) := fun l => (split _).2.2.1 ⟨l,yes⟩
  have b : ¬large (fetchWord s.arch) := fun l => (split _).2.2.2 ⟨l,yes⟩
  simp [rowStep,a,b]

/-- A single byte-fetched relation satisfies every complete original native
    memory proposition, including the class on which native ARM is stuck. -/
theorem all_roots : original rowStep := by
  refine ⟨fun pre w b => (WB.exact_original ..).mpr ?_,fun pre h sg b => (NWB.exact_original ..).mpr ?_,
    (WBOutside.exact_original _).mpr ?_⟩
  · intro n i d s t img
    have raw := (fetchWord_iff ..).mpr img
    have cls : large (fetchWord s.arch) := raw ▸ Writeback.fixed ..
    exact (large_iff s t cls).trans ((WB.exact_original ..).mp (WB.all_source_roots pre w b) n i d s t img)
  · intro n i d s t img
    have raw := (fetchWord_iff ..).mpr img
    have cls : small (fetchWord s.arch) := raw ▸ NarrowWriteback.fixed ..
    exact (small_iff s t cls).trans ((NWB.exact_original ..).mp (NWB.all_source_roots pre h sg b) n i d s t img)
  · intro w s t img
    exact outside_iff s t ((fetchWord_iff ..).mpr img.2 ▸ img.1)

def agree [VmMeta Meta] (r : BitVec 32) (y : CpuState O Meta) : Prop :=
  let n := r.extractLsb' 5 5
  let i := r.extractLsb' 12 9
  let d := r.extractLsb' 0 5
  let pre := r.getLsbD 11
  let w := r.getLsbD 30
  let sg := r.getLsbD 23
  let b := r.getLsbD 22
  if outside r then y.status≠.Running
  else if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready (dm y) n ∧ Writeback.separate n d ∧
    (if small r then NarrowMemory.allowed w sg b y (Writeback.address pre (dm y) n i)
     else RegisterOffset.allowed w b y (Writeback.address pre (dm y) n i))=true
  else y.status≠.Running

theorem comparison [VmMeta Meta] (R : State → State → Prop) (org : original R) (p : CpuProgram O Meta)
    (s : State) (y : CpuState O Meta) (rel : Related s y) (area : domain (fetchWord s.arch)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    agree (fetchWord s.arch) y := by
  let r := fetchWord s.arch
  change _ ↔ agree r y
  have arch : dm y=s.arch := rel.symm
  obtain sm|lg|out := (split r).1.mp area
  · have no : ¬outside r := fun h => (split _).2.2.1 ⟨sm,h⟩
    have eqn := (NarrowWriteback.complete r).mp sm
    have c := NWB.original_comparison_iff _ _ _ _ R (org.2.1 ..) p s y _ _ _ rel ((fetchWord_iff ..).mp eqn)
    unfold agree
    rw [ite_eq_right no,ite_eq_left sm,arch]
    exact c
  · have no : ¬outside r := fun h => (split _).2.2.2 ⟨lg,h⟩
    have ns : ¬small r := fun h => (split _).2.1 ⟨h,lg⟩
    have eqn := (Writeback.complete r).mp lg
    have c := WB.original_comparison_iff _ _ _ R (org.1 ..) p s y _ _ _ rel ((fetchWord_iff ..).mp eqn)
    unfold agree
    rw [ite_eq_right no,ite_eq_right ns,arch]
    exact c
  · have eqn := (WritebackOutside.complete r).mp out
    have c := WBOutside.original_comparison_iff R org.2.2 p s y rel _ _ _ _ _ _ ((fetchWord_iff ..).mp eqn)
    unfold agree
    rw [ite_eq_left out]
    exact c

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (area : domain (fetchWord s.arch)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
      (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔ agree (fetchWord s.arch) y :=
  comparison rowStep all_roots p s y rel area


theorem field_bijection (r : BitVec 32) (x : BitVec 11) (i : BitVec 9) (m : BitVec 2) (n d : BitVec 5) :
    r=x++i++m++n++d ↔ r.extractLsb' 21 11=x ∧ r.extractLsb' 12 9=i ∧ r.extractLsb' 10 2=m ∧
      r.extractLsb' 5 5=n ∧ r.extractLsb' 0 5=d := by
  constructor
  · rintro rfl
    bv_normalize
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    bv_normalize

/-- Every high field leaves both index modes and all 2^19 imm9, base and
    destination fields free inside the four class masks. -/
theorem low_independent (x : BitVec 11) (i j : BitVec 9) (p q : Bool) (n d n' d' : BitVec 5) :
    let r := x++i++Writeback.tag p++n++d
    let t := x++j++Writeback.tag q++n'++d'
    (domain r ↔ domain t) ∧ (small r ↔ small t) ∧ (large r ↔ large t) ∧ (outside r ↔ outside t) := by
  let test (m v : BitVec 11) (imm : BitVec 9) (pre : Bool) (rn rt : BitVec 5) :=
    (x++imm++Writeback.tag pre++rn++rt) &&& (m++0#9++1#2++0#5++0#5) = v++0#9++1#2++0#5++0#5
  have top (m v : BitVec 11) (imm : BitVec 9) (pre : Bool) (rn rt : BitVec 5) :
      test m v imm pre rn rt ↔ x &&& m=v := by
    cases pre <;> simp only [test,@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,
      @BitVec.and_append 11 9,BitVec.and_zero,@append_eq 27 5,@append_eq 22 5,@append_eq 20 2,@append_eq 11 9]
    all_goals simp +decide only [and_true]
  change (test 505 448 i p n d ↔ test 505 448 j q n' d') ∧ (test 1529 448 i p n d ↔ test 1529 448 j q n' d') ∧
    (test 1533 1472 i p n d ↔ test 1533 1472 j q n' d') ∧ (test 1533 1476 i p n d ↔ test 1533 1476 j q n' d')
  simp only [top,iff_self,and_self]

def words (p : BitVec 32 → Bool) :=
  ((List.range 2048).countP fun k => p (BitVec.ofNat 11 k ++ 0#9 ++ 1#2 ++ 0#5 ++ 0#5)) * 2 * 2^19

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem counts : words (fun r => decide (domain r))=16777216 ∧ words (fun r => decide (small r))=8388608 ∧
    words (fun r => decide (large r))=4194304 ∧ words (fun r => decide (outside r))=4194304 := by decide +kernel

#print axioms field_bijection
#print axioms low_independent
#print axioms counts
#print axioms split
#print axioms all_roots
#print axioms comparison
#print axioms fetched_comparison
end HOLBridge.Physical.WritebackPartition
