import NarrowMemoryTransfer

namespace HOLBridge.Physical.Narrow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (word_numeric bytesAt ready ready_iff fetched_bytes)
open HOLBridge.NarrowMemory (word address fullStep fullTrace allowed doneState)

def sourceStep (w sg b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (s t : State) :=
  interpret (outcome w sg b) (fun _ _ => False) n i d s t

theorem exact_original (w sg b : Bool) (R : State → State → Prop) : interpret (original w sg b) R ↔
    ∀ n i d s t, bytesAt s.arch (word w sg b n i d) → (R s t ↔ sourceStep w sg b n i d s t) := by
  have shape : interpret (original w sg b) R ↔ ∀ n i d s t, interpret (guard w sg b) R n i d s t →
      (R s t ↔ interpret (outcome w sg b) R n i d s t) := by
    cases w <;> cases sg <;> cases b
    · exact bnStore_structure R
    · exact bnLoad_structure R
    · exact bsX_structure R
    · exact bsW_structure R
    · exact hnStore_structure R
    · exact hnLoad_structure R
    · exact hsX_structure R
    · exact hsW_structure R
  refine shape.trans ⟨fun h n i d s t img => ?_,fun h n i d s t img => ?_⟩
  · exact (h n i d s t ((guard_iff ..).mpr img)).trans ((exact_wires ..).trans (exact_wires ..).symm)
  · exact (h n i d s t ((guard_iff ..).mp img)).trans ((exact_wires ..).trans (exact_wires ..).symm).symm

def rowStep (s t : State) : Prop :=
  let r := RegMemory.fetchWord s.arch
  r &&& 0xbf000000#32=0x39000000#32 ∧
    sourceStep (r.getLsbD 30) (r.getLsbD 23) (r.getLsbD 22) (r.extractLsb' 5 5) (r.extractLsb' 10 12)
      (r.extractLsb' 0 5) s t

theorem all_source_roots (w sg b : Bool) : interpret (original w sg b) rowStep := by
  apply (exact_original ..).mpr
  intro n i d s t img
  obtain ⟨wi,sgn,ld,rn,im,rd,_,_⟩ := NarrowMemory.fields w sg b n i d
  simp only [rowStep,(RegMemory.fetchWord_iff ..).mpr img,NarrowMemory.fixed,wi,sgn,ld,rn,im,rd]
  exact and_iff_right trivial

theorem native_total [VmMeta Meta] (w sg b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (s : CpuState O Meta) (h : History) (t : State) (img : bytesAt (dm s) (word w sg b n i d)) :
    let a := address w i (dm s) n
    rowStep ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n →
      t=⟨dm (doneState w sg b s a d),event w sg b a::h⟩) :=
  ((exact_original ..).mp (all_source_roots w sg b) n i d _ t img).trans (outcome_iff ..)

theorem comparison_iff [VmMeta Meta] (w sg b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (img : bytesAt s.arch (word w sg b n i d)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
       allowed w sg b y (address w i s.arch n)=true else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let ea := address w i (dm y) n
  let z := doneState w sg b y ea d
  let post : State := ⟨dm z,event w sg b ea::h⟩
  have native (t : State) := native_total w sg b n i d y h t img
  have actual (u : CpuState O Meta) := fullStep p y u w sg b n i d ((fetched_bytes ..).mpr img)
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have existsNative := (native post).mpr ⟨align,fun _ => rfl⟩
    constructor
    · intro bi
      obtain ⟨u,st,re⟩ := bi.1 post existsNative
      obtain ⟨run,out⟩ := (actual u).mp st
      have pc := congrArg Arch.pc re
      change z.pc=u.pc at pc
      have advance : z.pc=y.pc+4 := by cases w <;> cases sg <;> cases b <;> rfl
      have changed : y.pc+4#64 ≠ y.pc := by
        intro e
        exact (by decide : 4#64≠0#64) ((BitVec.add_right_inj y.pc).mp (e.trans (BitVec.add_zero y.pc).symm))
      rw [advance,out] at pc
      by_cases ex : y.mem.canExec y.pc 4=true
      · rw [ite_eq_left ⟨align,ex⟩] at pc
        by_cases sp : checkRegSPAligned y (Reg.fromSPBits n)=true
        · rw [ite_eq_left sp] at pc
          by_cases data : allowed w sg b y (address w i (dm y) n)=true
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

theorem original_comparison_iff [VmMeta Meta] (w sg b : Bool) (R : State → State → Prop)
    (proof : interpret (original w sg b) R) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (rel : Related s y) (img : bytesAt s.arch (word w sg b n i d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
      allowed w sg b y (address w i s.arch n)=true else y.status≠.Running := by
  have eqn (t : State) : R s t ↔ rowStep s t :=
    ((exact_original ..).mp proof n i d s t img).trans
      ((exact_original ..).mp (all_source_roots w sg b) n i d s t img).symm
  simp only [eqn]
  exact comparison_iff w sg b n i d p s y rel img

theorem raw_comparison_iff [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (mask : RegMemory.fetchWord s.arch &&& 0xbf000000#32=0x39000000#32) :
    let r := RegMemory.fetchWord s.arch
    let w := r.getLsbD 30
    let sg := r.getLsbD 23
    let b := r.getLsbD 22
    let n := r.extractLsb' 5 5
    let i := r.extractLsb' 10 12
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
      allowed w sg b y (address w i s.arch n)=true else y.status≠.Running := by
  exact comparison_iff _ _ _ _ _ ((RegMemory.fetchWord s.arch).extractLsb' 0 5) p s y rel
    ((RegMemory.fetchWord_iff ..).mp ((NarrowMemory.complete ..).mp mask))

theorem observations (p : Program) (y u : Arm64.State) (h : History) (t : State)
    (w sg b : Bool) (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (img : bytesAt (dm y) (word w sg b n i d))
    (st : rowStep ⟨dm y,h⟩ t) :
    let a := address w i (dm y) n
    (ready (dm y) n → t.history=event w sg b a::h) ∧
    stepEffects p y u=.pc y.pc :: (if y.mem.canExec y.pc 4=true ∧ checkRegSPAligned y (Reg.fromSPBits n)=true ∧
      allowed w sg b y a=true then NarrowMemory.baseEvent w sg b a :: (if y.dit then [] else
      [.nonDit [NarrowMemory.packed w (if sg || b then y.mem else u.mem) a]]) else []) := by
  have ct := (native_total _ _ _ _ _ _ _ _ _ img).mp st
  exact ⟨fun ok => congrArg NativeFields.history (ct.2 ok),
    by simpa only [ct.1,true_and] using fullTrace p y u w sg b n i d ((fetched_bytes ..).mpr img)⟩

/-- Every shared byte image has an executable representative exactly under the
    original disjointness condition for stores. Permissions can be chosen
    without changing any byte, vector, flag or scalar register. -/
theorem matched_entries (a : Arch) (seed : CpuState O Unit) (h : History) (w sg b : Bool)
    (n : BitVec 5) (i : BitVec 12) (d : BitVec 5) (img : bytesAt a (word w sg b n i d))
    (aligned : a.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ y : CpuState O Unit, Related (⟨a,h⟩ : State) y ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.read32 y.pc=word w sg b n i d ∧ y.mem.canExec y.pc 4=true ∧
      checkRegSPAligned y (Reg.fromSPBits n)=true ∧ allowed w sg b y (address w i a n)=true) ↔
      ready a n ∧ ((sg || b)=false → SiteMemory.separateFor (NarrowMemory.length w) a.pc (address w i a n)) := by
  constructor
  · rintro ⟨y,rel,_,_,_,ex,sp,data⟩
    change a=dm y at rel
    subst a
    refine ⟨(ready_iff ..).mpr sp,?_⟩
    intro store
    rw [allowed,ite_eq_right (by simp [store])] at data
    exact SiteMemory.writable_disjoint_for _ y.mem y.pc _ ex data
  · rintro ⟨sp,disjoint⟩
    have avail : ∃ y : CpuState O Unit, dm y=a ∧ y.status=seed.status ∧ y.mem.canExec a.pc 4=true ∧
        allowed w sg b y (address w i a n)=true := by
      cases op : sg || b
      · simpa only [allowed,op,Bool.false_eq_true,↓reduceIte] using
          (SiteMemory.store_permission_coverage_for _ a seed _).mpr (disjoint op)
      · simpa only [allowed,op,↓reduceIte] using SiteMemory.load_permission_coverage_for (NarrowMemory.length w) a seed (address w i a n)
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
end HOLBridge.Physical.Narrow
