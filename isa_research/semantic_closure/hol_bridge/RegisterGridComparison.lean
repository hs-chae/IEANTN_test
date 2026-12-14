import RegisterGridPartition

namespace HOLBridge.Physical.RegisterPartition
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes rowWord)
open HOLBridge.RegisterGrid (word address valid)
open RegMemory (fetchWord fetchWord_iff)
open RegisterNarrow (leaf Key)
set_option maxRecDepth 64000
set_option maxHeartbeats 2000000

def native (q : Slot) (sh : BitVec 1) (n m d : BitVec 5) (s t : State) := match q with
  | .narrow key => RegisterNarrow.sourceStep key n m d s t
  | .wide w b => RegMemory.sourceStep w b (sh.getLsbD 0) n m d s t
  | .missing _ => False

def rowStep (s t : State) : Prop :=
  let r := fetchWord s.arch
  RegisterGrid.domain r ∧ native (rawSlot r) (r.extractLsb' 12 1) (r.extractLsb' 5 5)
    (r.extractLsb' 16 5) (r.extractLsb' 0 5) s t

def originals (R : State → State → Prop) :=
  (∀ k, interpret (leaf k).original R) ∧ (∀ w b sh, interpret (RegMemory.original w b sh) R) ∧
    (∀ g, interpret (rejection g).original R)

theorem all_roots : originals rowStep := by
  refine ⟨fun key => (RegisterNarrow.exact_original ..).mpr ?_,fun w b sh => (RegMemory.exact_original ..).mpr ?_,
    fun g => (rejected_original ..).mpr ?_⟩
  · intro n m d s t img
    let x := leaf key
    obtain ⟨k,rn,rm,rt,opt,sc,_,_,_,_,_⟩ := RegisterGrid.fields x.kind x.option x.scaled n m d
    change bytesAt s.arch (word x.kind x.option x.scaled n m d) at img
    have sl : slot x.kind x.option x.scaled=.narrow key := narrow_slot key
    simp only [rowStep,rawSlot,(fetchWord_iff ..).mpr img,k,rn,rm,rt,opt,sc,sl,native]
    exact and_iff_right (RegisterGrid.fixed ..)
  · intro n m d s t img
    rw [←wide_word] at img
    obtain ⟨k,rn,rm,rt,opt,sc,_,_,_,_,_⟩ := RegisterGrid.fields (.wide w b) 3#3 (RegMemory.scale sh) n m d
    have bit : (RegMemory.scale sh).getLsbD 0=sh := by cases sh <;> rfl
    simp only [rowStep,rawSlot,(fetchWord_iff ..).mpr img,k,rn,rm,rt,opt,sc,wide_slot,native,bit]
    exact and_iff_right (RegisterGrid.fixed ..)
  · intro r s t img st
    obtain ⟨area,st⟩ := st
    have raw := (fetchWord_iff ..).mpr img.2
    rw [raw] at area st
    have rep := (RegisterGrid.complete r).mp area
    have mask := (mask_word g _ _ _ _ _ _).mp (rep ▸ img.1)
    have out := (gap_fields _ g _ _).mpr mask
    unfold rawSlot at st
    rw [out] at st
    exact st

theorem narrow_total [VmMeta Meta] (key : Key) (n m d : BitVec 5) (s : CpuState O Meta) (h : History)
    (t : State) (img : bytesAt (dm s) ((leaf key).word n m d)) :
    let x := leaf key
    let ea := address x.kind x.option x.scaled (dm s) n m
    rowStep ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n →
      t=⟨dm (Unscaled.result x.kind s ea d),Narrow.event x.half x.sign x.control ea::h⟩) :=
  ((RegisterNarrow.exact_original ..).mp (all_roots.1 key) n m d _ t img).trans (RegisterNarrow.outcome_iff ..)

private theorem narrowStep [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta) (key : Key) (n m d : BitVec 5)
    (raw : s.mem.read32 s.pc=(leaf key).word n m d) :
    let x := leaf key
    let ea := address x.kind x.option x.scaled (dm s) n m
    Step p s t ↔ s.status=.Running ∧ t=(if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ valid x.kind x.option x.scaled=true then
      if checkRegSPAligned s (Reg.fromSPBits n) then
        if Unscaled.allowed x.kind s ea then Unscaled.result x.kind s ea d else s.setStatus (.Exception "permission fault")
      else s.setStatus (.Exception "SP alignment fault") else {s with status:=.Halted}) := by
  have no : ¬Unscaled.hint (leaf key).kind := by simp [Unscaled.hint,RegisterNarrow.Leaf.kind]
  have live : Unscaled.reserved (leaf key).kind=false := rfl
  simpa only [RegisterGrid.enabled,live,and_true,RegisterGrid.checked,ite_eq_right no] using
    RegisterGrid.fullStep p s t (leaf key).kind (leaf key).option (leaf key).scaled n m d raw

private theorem advance [VmMeta Meta] (x : RegisterNarrow.Leaf) (s : CpuState O Meta) (ea : BitVec 64) (d : BitVec 5) :
    (Unscaled.result x.kind s ea d).pc=s.pc+4 := by
  obtain ⟨h,sg,b,o,sh,original,guard,outcome⟩ := x
  cases h <;> cases sg <;> cases b <;> rfl

theorem narrow_comparison [VmMeta Meta] (key : Key) (n m d : BitVec 5)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (img : bytesAt s.arch ((leaf key).word n m d)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧ valid (leaf key).kind (leaf key).option (leaf key).scaled=true ∧
       Unscaled.allowed (leaf key).kind y (address (leaf key).kind (leaf key).option (leaf key).scaled s.arch n m)=true else y.status≠.Running := by
  obtain ⟨a,h⟩ := s
  change a=dm y at rel
  subst a
  let ea := address (leaf key).kind (leaf key).option (leaf key).scaled (dm y) n m
  let z := Unscaled.result (leaf key).kind y ea d
  let post : State := ⟨dm z,Narrow.event (leaf key).half (leaf key).sign (leaf key).control ea::h⟩
  have native (t : State) := narrow_total key n m d y h t img
  have actual (u : CpuState O Meta) := narrowStep p y u key n m d ((fetched_bytes ..).mpr img)
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have existsNative := (native post).mpr ⟨align,fun _ => rfl⟩
    constructor
    · intro bi
      obtain ⟨u,st,re⟩ := bi.1 post existsNative
      obtain ⟨run,out⟩ := (actual u).mp st
      have pc := congrArg Arch.pc re
      change z.pc=u.pc at pc
      have moved : z.pc=y.pc+4 := advance (leaf key) y ea d
      have changed : y.pc+4#64 ≠ y.pc := by
        intro e
        exact (by decide : 4#64≠0#64) ((BitVec.add_right_inj y.pc).mp (e.trans (BitVec.add_zero y.pc).symm))
      rw [moved,out] at pc
      by_cases ex : y.mem.canExec y.pc 4=true ∧ valid (leaf key).kind (leaf key).option (leaf key).scaled=true
      · rw [ite_eq_left ⟨align,ex.1,ex.2⟩] at pc
        by_cases sp : checkRegSPAligned y (Reg.fromSPBits n)=true
        · rw [ite_eq_left sp] at pc
          by_cases data : Unscaled.allowed (leaf key).kind y (address (leaf key).kind (leaf key).option (leaf key).scaled (dm y) n m)=true
          · exact ⟨run,ex.1,(ready_iff ..).mpr sp,ex.2,data⟩
          · rw [ite_eq_right data] at pc
            exact False.elim (changed pc)
        · rw [ite_eq_right sp] at pc
          exact False.elim (changed pc)
      · rw [ite_eq_right (fun good => ex good.2)] at pc
        exact False.elim (changed pc)
    · rintro ⟨run,ex,ok,sep,acc⟩
      have natGraph (t : State) : rowStep ⟨dm y,h⟩ t ↔ t=post :=
        (native t).trans ((and_iff_right align).trans (imp_iff_right ok))
      have dmGraph (u : CpuState O Meta) : Step p y u ↔ u=z := by
        have step := actual u
        dsimp only at step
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

def agree [VmMeta Meta] (r : BitVec 32) (s : Arch) (y : CpuState O Meta) : Prop :=
  let n := r.extractLsb' 5 5
  let m := r.extractLsb' 16 5
  let sh := r.extractLsb' 12 1
  match rawSlot r with
  | .missing _ => y.status≠.Running
  | .narrow key =>
    let x := leaf key
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s n ∧
      valid x.kind x.option x.scaled=true ∧ Unscaled.allowed x.kind y (address x.kind x.option x.scaled s n m)=true
    else y.status≠.Running
  | .wide w b =>
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s n ∧
      RegisterOffset.allowed w b y (RegisterOffset.address w (sh.getLsbD 0) s n m)=true else y.status≠.Running

theorem comparison [VmMeta Meta] (R : State → State → Prop) (org : originals R) (p : CpuProgram O Meta) (s : State)
    (y : CpuState O Meta) (rel : Related s y) (area : RegisterGrid.domain (fetchWord s.arch)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      agree (fetchWord s.arch) s.arch y := by
  let r := fetchWord s.arch
  let k := Unscaled.kind r
  let o := r.extractLsb' 13 3
  let sh := r.extractLsb' 12 1
  let n := r.extractLsb' 5 5
  let m := r.extractLsb' 16 5
  let d := r.extractLsb' 0 5
  have rep : r=word k o sh n m d := (RegisterGrid.complete ..).mp area
  have img : bytesAt s.arch (word k o sh n m d) := (fetchWord_iff ..).mp rep
  have forms := slot_fields k o sh
  change _ ↔ agree r s.arch y
  unfold agree
  cases tag : rawSlot r with
  | narrow key =>
    have found : slot k o sh=.narrow key := tag
    rw [found] at forms
    obtain ⟨hk,ho,hs⟩ := of_decide_eq_true forms
    have nativeImg : bytesAt s.arch ((leaf key).word n m d) := by
      simpa only [RegisterNarrow.Leaf.word,hk,ho,hs] using img
    have eqn (t : State) : R s t ↔ rowStep s t :=
      ((RegisterNarrow.exact_original ..).mp (org.1 key) n m d s t nativeImg).trans
        ((RegisterNarrow.exact_original ..).mp (all_roots.1 key) n m d s t nativeImg).symm
    simp only [eqn]
    exact narrow_comparison key n m d p s y rel nativeImg
  | wide w b =>
    have found : slot k o sh=.wide w b := tag
    rw [found] at forms
    obtain ⟨hk,ho⟩ := of_decide_eq_true forms
    have scale : RegMemory.scale (sh.getLsbD 0)=sh := (by decide +kernel : ∀ q : BitVec 1, RegMemory.scale (q.getLsbD 0)=q) sh
    have nativeImg : bytesAt s.arch (rowWord w b n m d (RegMemory.scale (sh.getLsbD 0))) := by
      rw [scale,←wide_word,←hk,←ho]
      exact img
    exact RegMemory.original_comparison_iff w b (sh.getLsbD 0) R (org.2.1 ..) p s y n m d rel nativeImg
  | missing g =>
    have found : slot k o sh=.missing g := tag
    have mask := (mask_word g k o sh n m d).mpr ((gap_fields k g o sh).mp found)
    have stuck (t : State) := (rejected_original g R).mp (org.2.2 g) _ s t ⟨mask,img⟩
    have step (u : CpuState O Meta) := RegisterGrid.fullStep p y u k o sh n m d ((fetched_bytes ..).mpr (rel ▸ img))
    change _ ↔ y.status≠.Running
    constructor
    · intro bi run
      obtain ⟨t,nt,_⟩ := bi.2 _ ((step _).mpr ⟨run,rfl⟩)
      exact stuck t nt
    · intro stop
      exact ⟨fun t ht => False.elim (stuck t ht),fun u hu => False.elim (stop ((step u).mp hu).1)⟩

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (area : RegisterGrid.domain (fetchWord s.arch)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
      agree (fetchWord s.arch) s.arch y := comparison rowStep all_roots p s y rel area

#print axioms all_roots
#print axioms narrow_total
#print axioms narrow_comparison
#print axioms comparison
#print axioms fetched_comparison
end HOLBridge.Physical.RegisterPartition
