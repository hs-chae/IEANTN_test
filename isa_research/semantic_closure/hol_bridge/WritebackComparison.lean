import WritebackTransfer
import RegMemoryDispatch

namespace HOLBridge.Physical.WB
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (word_numeric bytesAt ready ready_iff fetched_bytes)
open HOLBridge.Writeback (word address separate fullStep fullTrace)
open HOLBridge.RegisterOffset (allowed doneState)

def sourceStep (pre w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s t : State) :=
  interpret (outcome pre w b) (fun _ _ => False) n i d s t

theorem exact_original (pre w b : Bool) (R : State → State → Prop) : interpret (original pre w b) R ↔
    ∀ n i d s t, bytesAt s.arch (word pre w b n i d) → (R s t ↔ sourceStep pre w b n i d s t) := by
  have shape : interpret (original pre w b) R ↔ ∀ n i d s t, interpret (guard pre w b) R n i d s t →
      (R s t ↔ interpret (outcome pre w b) R n i d s t) := by
    cases pre <;> cases w <;> cases b
    · exact postWstr_structure R
    · exact postWldr_structure R
    · exact postXstr_structure R
    · exact postXldr_structure R
    · exact preWstr_structure R
    · exact preWldr_structure R
    · exact preXstr_structure R
    · exact preXldr_structure R
  refine shape.trans ⟨fun h n i d s t img => ?_,fun h n i d s t img => ?_⟩
  · exact (h n i d s t ((guard_iff ..).mpr img)).trans (outcome_static ..)
  · exact (h n i d s t ((guard_iff ..).mp img)).trans (outcome_static ..).symm

def rowStep (s t : State) : Prop :=
  let r := RegMemory.fetchWord s.arch
  Writeback.domain r ∧
    sourceStep (r.getLsbD 11) (r.getLsbD 30) (r.getLsbD 22) (r.extractLsb' 5 5) (r.extractLsb' 12 9)
      (r.extractLsb' 0 5) s t

theorem all_source_roots (pre w b : Bool) : interpret (original pre w b) rowStep := by
  apply (exact_original ..).mpr
  intro n i d s t img
  obtain ⟨pi,wi,ld,rn,im,rd,_,_,_,_⟩ := Writeback.fields pre w b n i d
  simp only [rowStep,(RegMemory.fetchWord_iff ..).mpr img,pi,wi,ld,rn,im,rd]
  exact and_iff_right (Writeback.fixed ..)

theorem native_total [VmMeta Meta] (pre w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (s : CpuState O Meta) (h : History) (t : State) (img : bytesAt (dm s) (word pre w b n i d)) :
    let a := address pre (dm s) n i
    rowStep ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n ∧ separate n d →
      t=⟨dm (Writeback.finish pre w b n i d s),RegMemory.event w b a::h⟩) :=
  ((exact_original ..).mp (all_source_roots pre w b) n i d _ t img).trans (outcome_iff ..)

theorem comparison_iff [VmMeta Meta] (pre w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (img : bytesAt s.arch (word pre w b n i d)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧ separate n d ∧
       allowed w b y (address pre s.arch n i)=true else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let ea := address pre (dm y) n i
  let z := Writeback.finish pre w b n i d y
  let post : State := ⟨dm z,RegMemory.event w b ea::h⟩
  have native (t : State) := native_total pre w b n i d y h t img
  have actual (u : CpuState O Meta) := fullStep p y u pre w b n i d ((fetched_bytes ..).mpr img)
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
      by_cases ex : y.mem.canExec y.pc 4=true ∧ separate n d
      · rw [ite_eq_left ⟨align,ex.1,ex.2⟩] at pc
        by_cases sp : checkRegSPAligned y (Reg.fromSPBits n)=true
        · rw [ite_eq_left sp] at pc
          by_cases data : allowed w b y (address pre (dm y) n i)=true
          · exact ⟨run,ex.1,(ready_iff ..).mpr sp,ex.2,data⟩
          · rw [ite_eq_right data] at pc
            exact False.elim (changed pc)
        · rw [ite_eq_right sp] at pc
          exact False.elim (changed pc)
      · rw [ite_eq_right (fun good => ex good.2)] at pc
        exact False.elim (changed pc)
    · rintro ⟨run,ex,ok,sep,acc⟩
      have natGraph (t : State) : rowStep ⟨dm y,h⟩ t ↔ t=post :=
        (native t).trans ((and_iff_right align).trans (imp_iff_right ⟨ok,sep⟩))
      have dmGraph (u : CpuState O Meta) : Step p y u ↔ u=z := by
        have step := actual u
        rw [ite_eq_left ⟨align,ex,sep⟩,ite_eq_left ((ready_iff ..).mp ok),ite_eq_left acc] at step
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

theorem original_comparison_iff [VmMeta Meta] (pre w b : Bool) (R : State → State → Prop)
    (proof : interpret (original pre w b) R) (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (rel : Related s y) (img : bytesAt s.arch (word pre w b n i d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧ separate n d ∧
      allowed w b y (address pre s.arch n i)=true else y.status≠.Running := by
  have eqn (t : State) : R s t ↔ rowStep s t :=
    ((exact_original ..).mp proof n i d s t img).trans
      ((exact_original ..).mp (all_source_roots pre w b) n i d s t img).symm
  simp only [eqn]
  exact comparison_iff pre w b n i d p s y rel img

theorem raw_comparison_iff [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta)
    (rel : Related s y) (mask : Writeback.domain (RegMemory.fetchWord s.arch)) :
    let r := RegMemory.fetchWord s.arch
    let pre := r.getLsbD 11
    let w := r.getLsbD 30
    let b := r.getLsbD 22
    let n := r.extractLsb' 5 5
    let i := r.extractLsb' 12 9
    let d := r.extractLsb' 0 5
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧ separate n d ∧
      allowed w b y (address pre s.arch n i)=true else y.status≠.Running := by
  exact comparison_iff _ _ _ _ _ ((RegMemory.fetchWord s.arch).extractLsb' 0 5) p s y rel
    ((RegMemory.fetchWord_iff ..).mp ((Writeback.complete ..).mp mask))

theorem observations (p : Program) (y u : Arm64.State) (h : History) (t : State)
    (pre w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (img : bytesAt (dm y) (word pre w b n i d))
    (st : rowStep ⟨dm y,h⟩ t) :
    let a := address pre (dm y) n i
    (ready (dm y) n ∧ separate n d → t.history=RegMemory.event w b a::h) ∧
    stepEffects p y u=.pc y.pc :: (if y.mem.canExec y.pc 4=true ∧ separate n d ∧ checkRegSPAligned y (Reg.fromSPBits n)=true ∧
      allowed w b y a=true then RegisterOffset.baseEvent w b a :: (if y.dit then [] else
      [.nonDit [RegisterOffset.packed w (if b then y.mem else u.mem) a]]) else []) := by
  have ct := (native_total _ _ _ _ _ _ _ _ _ img).mp st
  exact ⟨fun ok => congrArg NativeFields.history (ct.2 ok),
    by simpa only [ct.1,true_and] using fullTrace p y u pre w b n i d ((fetched_bytes ..).mpr img)⟩

/-- Every shared byte image has an executable representative exactly under the
    original disjointness condition for stores. Permissions can be chosen
    without changing any byte, vector, flag or scalar register. -/
theorem matched_entries (a : Arch) (seed : CpuState O Unit) (h : History) (pre w b : Bool)
    (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (img : bytesAt a (word pre w b n i d))
    (aligned : a.pc.toNat%4=0) (run : seed.status=.Running) :
    (∃ y : CpuState O Unit, Related (⟨a,h⟩ : State) y ∧ y.status=.Running ∧ y.pc.toNat%4=0 ∧
      y.mem.read32 y.pc=word pre w b n i d ∧ y.mem.canExec y.pc 4=true ∧ separate n d ∧
      checkRegSPAligned y (Reg.fromSPBits n)=true ∧ allowed w b y (address pre a n i)=true) ↔
      ready a n ∧ separate n d ∧ (b=false → SiteMemory.separateFor (RegisterOffset.width w) a.pc (address pre a n i)) := by
  constructor
  · rintro ⟨y,rel,_,_,_,ex,sep,sp,data⟩
    change a=dm y at rel
    subst a
    refine ⟨(ready_iff ..).mpr sp,sep,?_⟩
    rintro rfl
    exact SiteMemory.writable_disjoint_for _ y.mem y.pc _ ex data
  · rintro ⟨sp,sep,disjoint⟩
    have avail : ∃ y : CpuState O Unit, dm y=a ∧ y.status=seed.status ∧ y.mem.canExec a.pc 4=true ∧
        allowed w b y (address pre a n i)=true := by
      cases b
      · exact (SiteMemory.store_permission_coverage_for _ a seed _).mpr (disjoint rfl)
      · exact SiteMemory.load_permission_coverage_for _ a seed _
    obtain ⟨y,form,status,ex,data⟩ := avail
    subst a
    exact ⟨y,rfl,status.trans run,aligned,(fetched_bytes ..).mpr img,ex,sep,(ready_iff ..).mp sp,data⟩

/-- Equal non-SP field values are rejected by the original Linux decoder.
    At an aligned PC the original HOL semantics admits every successor, even
    on a store; the Linux halt emits only its fetch-PC event. -/
theorem alias [VmMeta Meta] (p : CpuProgram O Meta) (s : CpuState O Meta) (pre w b : Bool)
    (n : BitVec 5) (i : BitVec 9) (h : History) (nonsp : n≠31#5)
    (img : bytesAt (dm s) (word pre w b n i n)) :
    (∀ t, rowStep ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0) ∧
    (∀ u, Step p s u ↔ s.status=.Running ∧ u={s with status:=.Halted}) := by
  have bad : ¬separate n n := fun permitted => nonsp (permitted rfl)
  refine ⟨fun t => ?_,fun u => ?_⟩
  · exact (native_total pre w b n i n s h t img).trans
      (and_iff_left (fun ⟨_,hit⟩ => False.elim (bad hit)))
  · rw [fullStep p s u pre w b n i n ((fetched_bytes ..).mpr img),
      ite_eq_right (fun ok => bad ok.2.2)]

theorem alias_event (p : Program) (s u : Arm64.State) (pre w b : Bool) (n : BitVec 5) (i : BitVec 9)
    (nonsp : n≠31#5) (img : bytesAt (dm s) (word pre w b n i n)) : stepEffects p s u=[.pc s.pc] := by
  rw [fullTrace p s u pre w b n i n ((fetched_bytes ..).mpr img),
    ite_eq_right (fun ok => nonsp (ok.2.2.1 rfl))]

theorem sp_zr : separate 31#5 31#5 := fun _ => rfl

/-- Each base field aliases precisely its own non-31 data field. -/
theorem alias_pairs :
    ((List.range 32).map fun n => (List.range 32).countP fun d =>
      !(decide (separate (BitVec.ofNat 5 n) (BitVec.ofNat 5 d)))).sum=31 := by decide +kernel

#print axioms alias
#print axioms alias_event
#print axioms alias_pairs
#print axioms matched_entries
#print axioms all_source_roots
#print axioms native_total
#print axioms comparison_iff
#print axioms original_comparison_iff
#print axioms raw_comparison_iff
#print axioms observations
end HOLBridge.Physical.WB
