import ImmMemoryFormulaTransfer
import RegMemoryDispatch

namespace HOLBridge.Physical.ImmMemory
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (word_numeric bytesAt ready ready_iff fetched_bytes)
open HOLBridge.ImmediateMemory (word address fullStep fullTrace)
open HOLBridge.RegisterOffset (allowed doneState)

def sourceStep (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (s t : State) :=
  interpret (outcome w b) (fun _ _ => False) n i d s t

theorem exact_original (w b : Bool) (R : State → State → Prop) : interpret (original w b) R ↔
    ∀ n i d s t, bytesAt s.arch (word w b n i d) → (R s t ↔ sourceStep w b n i d s t) := by
  have shape : interpret (original w b) R ↔ ∀ n i d s t, interpret (guard w b) R n i d s t →
      (R s t ↔ interpret (outcome w b) R n i d s t) := by
    cases w <;> cases b
    · exact immWstr_structure R
    · exact immWldr_structure R
    · exact immXstr_structure R
    · exact immXldr_structure R
  refine shape.trans ⟨fun h n i d s t img => ?_,fun h n i d s t img => ?_⟩
  · exact (h n i d s t ((guard_iff ..).mpr img)).trans (outcome_static ..)
  · exact (h n i d s t ((guard_iff ..).mp img)).trans (outcome_static ..).symm

def rowStep (s t : State) : Prop :=
  let r := RegMemory.fetchWord s.arch
  r &&& 0xbf800000#32=0xb9000000#32 ∧
    sourceStep (r.getLsbD 30) (r.getLsbD 22) (r.extractLsb' 5 5) (r.extractLsb' 10 12)
      (r.extractLsb' 0 5) s t

theorem all_source_roots (w b : Bool) : interpret (original w b) rowStep := by
  apply (exact_original ..).mpr
  intro n i d s t img
  obtain ⟨wi,ld,rn,im,rd,_,_⟩ := ImmediateMemory.fields w b n i d
  simp only [rowStep,(RegMemory.fetchWord_iff ..).mpr img,ImmediateMemory.fixed,wi,ld,rn,im,rd]
  exact and_iff_right trivial

theorem native_total [VmMeta Meta] (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (s : CpuState O Meta) (h : History) (t : State) (img : bytesAt (dm s) (word w b n i d)) :
    let a := address w i (dm s) n
    rowStep ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n →
      t=⟨dm (doneState w b s a d),RegMemory.event w b a::h⟩) :=
  ((exact_original ..).mp (all_source_roots w b) n i d _ t img).trans (outcome_iff ..)

theorem comparison_iff [VmMeta Meta] (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (img : bytesAt s.arch (word w b n i d)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
       allowed w b y (address w i s.arch n)=true else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let ea := address w i (dm y) n
  let z := doneState w b y ea d
  let post : State := ⟨dm z,RegMemory.event w b ea::h⟩
  have native (t : State) := native_total w b n i d y h t img
  have actual (u : CpuState O Meta) := fullStep p y u w b n i d ((fetched_bytes ..).mpr img)
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have existsNative := (native post).mpr ⟨align,fun _ => rfl⟩
    constructor
    · intro bi
      obtain ⟨u,st,re⟩ := bi.1 post existsNative
      obtain ⟨run,out⟩ := (actual u).mp st
      have pc := congrArg Arch.pc re
      change z.pc=u.pc at pc
      have advance : z.pc=y.pc+4 := by cases w <;> cases b <;> rfl
      have changed : y.pc+4#64 ≠ y.pc := by
        intro e
        exact (by decide : 4#64≠0#64) ((BitVec.add_right_inj y.pc).mp (e.trans (BitVec.add_zero y.pc).symm))
      rw [advance,out] at pc
      by_cases ex : y.mem.canExec y.pc 4=true
      · rw [ite_eq_left ⟨align,ex⟩] at pc
        by_cases sp : checkRegSPAligned y (Reg.fromSPBits n)=true
        · rw [ite_eq_left sp] at pc
          by_cases data : allowed w b y (address w i (dm y) n)=true
          · exact ⟨run,ex,(ready_iff ..).mpr sp,data⟩
          · rw [ite_eq_right data] at pc
            exact False.elim (changed pc)
        · rw [ite_eq_right sp] at pc
          exact False.elim (changed pc)
      · rw [ite_eq_right (fun good => ex good.2)] at pc
        exact False.elim (changed pc)
    · rintro ⟨run,ex,ok,acc⟩
      have natGraph (t : State) : rowStep ⟨dm y,h⟩ t ↔ t=post :=
        (native t).trans ((and_iff_right align).trans (imp_iff_right ok))
      have dmGraph (u : CpuState O Meta) : Step p y u ↔ u=z := by
        have step := actual u
        rw [ite_eq_left ⟨align,ex⟩,ite_eq_left ((ready_iff ..).mp ok),ite_eq_left acc] at step
        exact step.trans (and_iff_right run)
      constructor
      · intro t st
        obtain rfl := (natGraph _).mp st
        exact ⟨_,(dmGraph _).mpr rfl,rfl⟩
      · intro u st
        obtain rfl := (dmGraph _).mp st
        exact ⟨_,existsNative,rfl⟩
  · rw [ite_eq_right align]
    constructor
    · intro bi run
      obtain ⟨t,nt,_⟩ := bi.2 _ ((noFetchStep p y _ run (.inl align)).mpr rfl)
      exact align ((native t).mp nt).1
    · intro stop
      exact ⟨fun t nt => False.elim (align ((native t).mp nt).1),fun u st => False.elim (stop ((actual u).mp st).1)⟩

theorem original_comparison_iff [VmMeta Meta] (w b : Bool) (R : State → State → Prop)
    (proof : interpret (original w b) R) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (rel : Related s y) (img : bytesAt s.arch (word w b n i d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
      allowed w b y (address w i s.arch n)=true else y.status≠.Running := by
  have eqn (t : State) : R s t ↔ rowStep s t :=
    ((exact_original ..).mp proof n i d s t img).trans
      ((exact_original ..).mp (all_source_roots w b) n i d s t img).symm
  simp only [eqn]
  exact comparison_iff w b n i d p s y rel img

theorem raw_comparison_iff [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (mask : RegMemory.fetchWord s.arch &&& 0xbf800000#32=0xb9000000#32) :
    let r := RegMemory.fetchWord s.arch
    let w := r.getLsbD 30
    let b := r.getLsbD 22
    let n := r.extractLsb' 5 5
    let i := r.extractLsb' 10 12
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
      allowed w b y (address w i s.arch n)=true else y.status≠.Running := by
  exact comparison_iff _ _ _ _ ((RegMemory.fetchWord s.arch).extractLsb' 0 5) p s y rel
    ((RegMemory.fetchWord_iff ..).mp ((ImmediateMemory.complete ..).mp mask))

theorem observations (p : Program) (y u : Arm64.State) (h : History) (t : State)
    (w b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (img : bytesAt (dm y) (word w b n i d))
    (st : rowStep ⟨dm y,h⟩ t) :
    let a := address w i (dm y) n
    (ready (dm y) n → t.history=RegMemory.event w b a::h) ∧
    stepEffects p y u=.pc y.pc :: (if y.mem.canExec y.pc 4=true ∧ checkRegSPAligned y (Reg.fromSPBits n)=true ∧
      allowed w b y a=true then RegisterOffset.baseEvent w b a :: (if y.dit then [] else
      [.nonDit [RegisterOffset.packed w (if b then y.mem else u.mem) a]]) else []) := by
  have ct := (native_total _ _ _ _ _ _ _ _ img).mp st
  exact ⟨fun ok => congrArg NativeFields.history (ct.2 ok),
    by simpa only [ct.1,true_and] using fullTrace p y u w b n i d ((fetched_bytes ..).mpr img)⟩

/-- Every shared byte image has an executable representative exactly under the
    original disjointness condition for stores. Permissions can be chosen
    without changing any byte, vector, flag or scalar register. -/
theorem matched_entries (a : Arch) (seed : CpuState O Unit) (h : History) (w b : Bool)
    (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (img : bytesAt a (word w b n i d))
    (aligned : a.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ y : CpuState O Unit, Related (⟨a,h⟩ : State) y ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.read32 y.pc=word w b n i d ∧ y.mem.canExec y.pc 4=true ∧
      checkRegSPAligned y (Reg.fromSPBits n)=true ∧ allowed w b y (address w i a n)=true) ↔
      ready a n ∧ (b=false → SiteMemory.separateFor (RegisterOffset.width w) a.pc (address w i a n)) := by
  constructor
  · rintro ⟨y,rel,_,_,_,ex,sp,data⟩
    change a=dm y at rel
    subst a
    refine ⟨(ready_iff ..).mpr sp,?_⟩
    rintro rfl
    exact SiteMemory.writable_disjoint_for _ y.mem y.pc _ ex data
  · rintro ⟨sp,disjoint⟩
    have avail : ∃ y : CpuState O Unit, dm y=a ∧ y.status=seed.status ∧ y.mem.canExec a.pc 4=true ∧
        allowed w b y (address w i a n)=true := by
      cases b
      · exact (SiteMemory.store_permission_coverage_for _ a seed _).mpr (disjoint rfl)
      · exact SiteMemory.load_permission_coverage_for _ a seed _
    obtain ⟨y,form,status,ex,data⟩ := avail
    subst a
    exact ⟨y,rfl,status.trans run,aligned,(fetched_bytes ..).mpr img,ex,(ready_iff ..).mp sp,data⟩

#print axioms matched_entries
#print axioms all_source_roots
#print axioms native_total
#print axioms comparison_iff
#print axioms original_comparison_iff
#print axioms raw_comparison_iff
#print axioms observations
end HOLBridge.Physical.ImmMemory
