import MemoryOutsideComparison

namespace HOLBridge.Physical.ImmediatePartition
open Arm64 HOLBridge.StatePorts
open HOLBridge.FamilyMemory (bytesAt ready)
open RegMemory (fetchWord fetchWord_iff)

abbrev domain (r : BitVec 32) := r &&& 0x3f000000#32=0x39000000#32
abbrev small (r : BitVec 32) := r &&& 0xbf000000#32=0x39000000#32
abbrev large (r : BitVec 32) := r &&& 0xbf800000#32=0xb9000000#32
abbrev outside (r : BitVec 32) := r &&& 0xbf800000#32=0xb9800000#32
abbrev prefetch (r : BitVec 32) := r &&& 0xffc00000#32=0xf9800000#32
abbrev dm668 (r : BitVec 32) := domain r ∧ ¬prefetch r

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private theorem prefix_split : ∀ (x : BitVec 10),
  (x &&& 252=228 ↔ x &&& 764=228 ∨ x &&& 766=740 ∨ x &&& 766=742) ∧
    ¬(x &&& 764=228 ∧ x &&& 766=740) ∧ ¬(x &&& 764=228 ∧ x &&& 766=742) ∧
    ¬(x &&& 766=740 ∧ x &&& 766=742) ∧ (x &&& 1023=998 → x &&& 766=742) := by decide +kernel

theorem split (r : BitVec 32) : (domain r ↔ small r ∨ large r ∨ outside r) ∧
    ¬(small r ∧ large r) ∧ ¬(small r ∧ outside r) ∧ ¬(large r ∧ outside r) ∧ (prefetch r → outside r) := by
  have decomp : ∃ (x : BitVec 10) (y : BitVec 22), r=x++y := by
    exact ⟨r.extractLsb' 22 10,r.extractLsb' 0 22,by bv_normalize⟩
  obtain ⟨x,y,rfl⟩ := decomp
  let eqMask (x : BitVec 10) (y : BitVec 22) (mask value : BitVec 10) :=
    ((x++y) &&& (mask++0#22) = value++0#22)
  have top (m v : BitVec 10) : eqMask x y m v ↔ x &&& m=v := by
    simp only [eqMask,BitVec.and_append,BitVec.and_zero,BitVec.append_left_inj]
  change (eqMask x y 252 228 ↔ eqMask x y 764 228 ∨ eqMask x y 766 740 ∨ eqMask x y 766 742) ∧
    ¬(eqMask x y 764 228 ∧ eqMask x y 766 740) ∧ ¬(eqMask x y 764 228 ∧ eqMask x y 766 742) ∧
    ¬(eqMask x y 766 740 ∧ eqMask x y 766 742) ∧ (eqMask x y 1023 998 → eqMask x y 766 742)
  simp only [top]
  exact prefix_split x

def original (R : State → State → Prop) :=
  (∀ w b, interpret (ImmMemory.original w b) R) ∧
  (∀ h sg b, interpret (Narrow.original h sg b) R) ∧ interpret outsideMem R

def rowStep (s t : State) : Prop :=
  let r := fetchWord s.arch
  (small r ∧ Narrow.rowStep s t) ∨ (large r ∧ ImmMemory.rowStep s t)

private theorem small_iff (s t : State) (yes : small (fetchWord s.arch)) :
    rowStep s t ↔ Narrow.rowStep s t := by
  have no : ¬large (fetchWord s.arch) := fun l => (split _).2.1 ⟨yes,l⟩
  constructor
  · rintro (⟨_,t⟩|⟨bad,_⟩)
    · exact t
    · exact False.elim (no bad)
  · exact fun st => Or.inl ⟨yes,st⟩
private theorem large_iff (s t : State) (yes : large (fetchWord s.arch)) :
    rowStep s t ↔ ImmMemory.rowStep s t := by
  have no : ¬small (fetchWord s.arch) := fun a => (split _).2.1 ⟨a,yes⟩
  constructor
  · rintro (⟨bad,_⟩|⟨_,t⟩)
    · exact False.elim (no bad)
    · exact t
  · exact fun st => Or.inr ⟨yes,st⟩
private theorem outside_iff (s t : State) (yes : outside (fetchWord s.arch)) :
    ¬rowStep s t := by
  have a : ¬small (fetchWord s.arch) := fun l => (split _).2.2.1 ⟨l,yes⟩
  have b : ¬large (fetchWord s.arch) := fun l => (split _).2.2.2.1 ⟨l,yes⟩
  simp [rowStep,a,b]

/-- A single byte-fetched relation satisfies every complete original native
    memory proposition, including the class on which native ARM is stuck. -/
theorem all_roots : original rowStep := by
  refine ⟨fun w b => (ImmMemory.exact_original ..).mpr ?_,fun h sg b => (Narrow.exact_original ..).mpr ?_,
    (MemOutside.exact_original _).mpr ?_⟩
  · intro n i d s t img
    have raw := (fetchWord_iff ..).mpr img
    have cls : large (fetchWord s.arch) := raw ▸ ImmediateMemory.fixed ..
    exact (large_iff s t cls).trans ((ImmMemory.exact_original ..).mp (ImmMemory.all_source_roots w b) n i d s t img)
  · intro n i d s t img
    have raw := (fetchWord_iff ..).mpr img
    have cls : small (fetchWord s.arch) := raw ▸ NarrowMemory.fixed ..
    exact (small_iff s t cls).trans ((Narrow.exact_original ..).mp (Narrow.all_source_roots h sg b) n i d s t img)
  · intro w s t img
    exact outside_iff s t ((fetchWord_iff ..).mpr img.2 ▸ img.1)

def agree [VmMeta Meta] (r : BitVec 32) (y : CpuState O Meta) : Prop :=
  let n := r.extractLsb' 5 5
  let i := r.extractLsb' 10 12
  let w := r.getLsbD 30
  let sg := r.getLsbD 23
  let b := r.getLsbD 22
  if outside r then y.status≠.Running
  else if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready (dm y) n ∧
    (if small r then NarrowMemory.allowed w sg b y (NarrowMemory.address w i (dm y) n)
     else RegisterOffset.allowed w b y (ImmediateMemory.address w i (dm y) n))=true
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
    have eqn := (NarrowMemory.complete r).mp sm
    have c := Narrow.original_comparison_iff _ _ _ R (org.2.1 ..) p s y _ _ _ rel ((fetchWord_iff ..).mp eqn)
    unfold agree
    rw [ite_eq_right no,ite_eq_left sm,arch]
    exact c
  · have no : ¬outside r := fun h => (split _).2.2.2.1 ⟨lg,h⟩
    have ns : ¬small r := fun h => (split _).2.1 ⟨h,lg⟩
    have eqn := (ImmediateMemory.complete r).mp lg
    have c := ImmMemory.original_comparison_iff _ _ R (org.1 ..) p s y _ _ _ rel ((fetchWord_iff ..).mp eqn)
    unfold agree
    rw [ite_eq_right no,ite_eq_right ns,arch]
    exact c
  · have eqn := (MemoryOutside.complete r).mp out
    have c := MemOutside.original_comparison_iff R org.2.2 p s y rel _ _ _ _ _ ((fetchWord_iff ..).mp eqn)
    unfold agree
    rw [ite_eq_left out]
    exact c

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (area : domain (fetchWord s.arch)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
      (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔ agree (fetchWord s.arch) y :=
  comparison rowStep all_roots p s y rel area

/-- Arbitrary low bits denote the independently decoded imm12, Rn and Rt.
    All class masks vanish on these 22 bits. -/
theorem low_independent (x : BitVec 10) (y z : BitVec 22) (m v : BitVec 10) :
    ((x++y) &&& (m++0#22)=v++0#22) ↔ ((x++z) &&& (m++0#22)=v++0#22) := by
  simp only [BitVec.and_append,BitVec.and_zero]

theorem field_bijection (r : BitVec 32) (x : BitVec 10) (y : BitVec 22) :
    r=x++y ↔ r.extractLsb' 22 10=x ∧ r.extractLsb' 0 22=y := by
  constructor
  · rintro rfl
    exact ⟨BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right⟩
  · rintro ⟨rfl,rfl⟩
    bv_normalize

theorem prefetch_on_outside (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) :
    prefetch (MemoryOutside.word w b n i d) ↔ w=true ∧ b=false := by
  unfold prefetch MemoryOutside.word
  change ((_ ++ i ++ n ++ d) &&& (1023#10 ++ 0#12 ++ 0#5 ++ 0#5) = 998#10 ++ 0#12 ++ 0#5 ++ 0#5) ↔ _
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 10 12,BitVec.and_zero]
  cases w <;> cases b <;> decide +kernel

def words (p : BitVec 32 → Bool) : Nat :=
  ((List.range 1024).countP fun k => p (BitVec.ofNat 10 k ++ 0#22)) * 2^22
theorem counts : words (fun r => decide (domain r))=67108864 ∧
    words (fun r => decide (small r))=33554432 ∧ words (fun r => decide (large r))=16777216 ∧
    words (fun r => decide (dm668 r))=62914560 ∧ words (fun r => decide (outside r ∧ dm668 r))=12582912 ∧
    words (fun r => decide (prefetch r))=4194304 := by decide +kernel
#print axioms field_bijection
#print axioms low_independent
#print axioms prefetch_on_outside
#print axioms counts
#print axioms split
#print axioms all_roots
#print axioms comparison
#print axioms fetched_comparison
end HOLBridge.Physical.ImmediatePartition
