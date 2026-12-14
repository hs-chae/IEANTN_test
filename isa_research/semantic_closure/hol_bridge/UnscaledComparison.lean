import UnscaledTransfer

namespace HOLBridge.Physical.UnscaledRow
open Arm64 HOLBridge.StatePorts HOLBridge.DeepMind
open HOLBridge.FamilyMemory (bytesAt ready ready_iff fetched_bytes)
open HOLBridge.Unscaled (Kind word kind address)
open RegMemory (fetchWord fetchWord_iff)
set_option maxRecDepth 64000
set_option maxHeartbeats 2000000

def sourceStep (a : Shared) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (s t : State) :=
  interpret (outcome a) (fun _ _ => False) n i d s t

theorem exact_original (a : Shared) (R : State → State → Prop) : interpret (original a) R ↔
    ∀ n i d s t, bytesAt s.arch (word (code a) n i d) → (R s t ↔ sourceStep a n i d s t) := by
  have shape : interpret (original a) R ↔ ∀ n i d s t, interpret (guard a) R n i d s t →
      (R s t ↔ interpret (outcome a) R n i d s t) := by
    cases a with
    | narrow h sg b =>
      cases h <;> cases sg <;> cases b
      · exact uBstore_structure R
      · exact uBload_structure R
      · exact uBsignedX_structure R
      · exact uBsignedW_structure R
      · exact uHstore_structure R
      · exact uHload_structure R
      · exact uHsignedX_structure R
      · exact uHsignedW_structure R
    | wide w b =>
      cases w <;> cases b
      · exact uWstore_structure R
      · exact uWload_structure R
      · exact uXstore_structure R
      · exact uXload_structure R
  refine shape.trans ⟨fun h n i d s t img => ?_,fun h n i d s t img => ?_⟩
  · exact (h n i d s t ((guard_iff ..).mpr img)).trans ((exact_wires ..).trans (exact_wires ..).symm)
  · exact (h n i d s t ((guard_iff ..).mp img)).trans ((exact_wires ..).trans (exact_wires ..).symm).symm

def isOutside : Kind → Bool | .outside _ _ => true | _ => false
abbrev unsupported (k : Kind) := isOutside k=true

theorem outside_word (k : Kind) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) :
    outside (word k n i d) ↔ unsupported k := by
  change ((Unscaled.high k ++ i ++ 0#2 ++ n ++ d) &&& (1533#11 ++ 0#9 ++ 3#2 ++ 0#5 ++ 0#5))=
    1476#11 ++ 0#9 ++ 0#2 ++ 0#5 ++ 0#5 ↔ _
  simp only [@BitVec.and_append 27 5,@BitVec.and_append 22 5,@BitVec.and_append 20 2,@BitVec.and_append 11 9,BitVec.and_zero]
  cases_enc k <;> decide +kernel

def native : Kind → BitVec 5 → BitVec 9 → BitVec 5 → State → State → Prop
  | .narrow h sg b => sourceStep (.narrow h sg b)
  | .wide w b => sourceStep (.wide w b)
  | .outside _ _ => fun _ _ _ _ _ => False

def rowStep (s t : State) : Prop :=
  let r := fetchWord s.arch
  Unscaled.domain r ∧ native (kind r) (r.extractLsb' 5 5) (r.extractLsb' 12 9) (r.extractLsb' 0 5) s t

def originals (R : State → State → Prop) := (∀ a, interpret (original a) R) ∧ interpret outsideUnscaled R

theorem all_roots : originals rowStep := by
  constructor
  · intro a
    apply (exact_original ..).mpr
    intro n i d s t img
    obtain ⟨k,rn,imm,rd,_,_,_,_⟩ := Unscaled.fields (code a) n i d
    simp only [rowStep,(fetchWord_iff ..).mpr img,k,rn,imm,rd,and_iff_right (Unscaled.fixed ..)]
    cases a <;> rfl
  · apply (outside_iff _).mpr
    intro r s t img st
    obtain ⟨area,st⟩ := st
    have raw := (fetchWord_iff ..).mpr img.2
    rw [raw] at area st
    have rep := (Unscaled.complete r).mp area
    have no := (outside_word (kind r) _ _ _).mp (rep ▸ img.1)
    cases hk : kind r with
    | narrow h sg b => rw [hk] at no; exact Bool.noConfusion no
    | wide w b => rw [hk] at no; exact Bool.noConfusion no
    | outside w b => rw [hk] at st; exact st

theorem native_total [VmMeta Meta] (a : Shared) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (s : CpuState O Meta) (h : History) (t : State) (img : bytesAt (dm s) (word (code a) n i d)) :
    let ea := address (dm s) n i
    rowStep ⟨dm s,h⟩ t ↔ s.pc.toNat%4=0 ∧ (ready (dm s) n →
        t=⟨dm (Unscaled.result (code a) s ea d),event (code a) ea::h⟩) :=
  ((exact_original ..).mp (all_roots.1 a) n i d _ t img).trans (outcome_iff ..)

theorem sharedStep [VmMeta Meta] (p : CpuProgram O Meta) (s t : CpuState O Meta) (a : Shared) (n : BitVec 5) (i : BitVec 9)
    (d : BitVec 5) (raw : s.mem.read32 s.pc=word (code a) n i d) :
    Step p s t ↔ s.status=.Running ∧ t=(if s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true then
      if checkRegSPAligned s (Reg.fromSPBits n) then
        if Unscaled.allowed (code a) s (address (dm s) n i) then Unscaled.result (code a) s (address (dm s) n i) d
        else s.setStatus (.Exception "permission fault")
      else s.setStatus (.Exception "SP alignment fault") else {s with status:=.Halted}) := by
  have no : ¬Unscaled.hint (code a) := by cases a <;> simp [Unscaled.hint,code]
  have live : Unscaled.reserved (code a)=false := by cases a <;> rfl
  simpa only [Unscaled.enabled,live,and_true,Unscaled.accepted,ite_eq_right no] using Unscaled.fullStep p s t (code a) n i d raw

private theorem progress [VmMeta Meta] (a : Shared) (s : CpuState O Meta) (ea : BitVec 64) (d : BitVec 5) :
    (Unscaled.result (code a) s ea d).pc=s.pc+4 := by cases_access a <;> rfl

theorem comparison_iff [VmMeta Meta] (a : Shared) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5)
    (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (img : bytesAt s.arch (word (code a) n i d)) :
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧
     (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
    if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready s.arch n ∧
       Unscaled.allowed (code a) y (address s.arch n i)=true else y.status≠.Running := by
  obtain ⟨arch,h⟩ := s
  change arch=dm y at rel
  subst arch
  let ea := address (dm y) n i
  let z := Unscaled.result (code a) y ea d
  let post : State := ⟨dm z,event (code a) ea::h⟩
  have native (t : State) := native_total a n i d y h t img
  have actual (u : CpuState O Meta) := sharedStep p y u a n i d ((fetched_bytes ..).mpr img)
  by_cases align : y.pc.toNat%4=0
  · rw [ite_eq_left align]
    have existsNative := (native post).mpr ⟨align,fun _ => rfl⟩
    constructor
    · intro bi
      obtain ⟨u,st,re⟩ := bi.1 post existsNative
      obtain ⟨run,out⟩ := (actual u).mp st
      have pc := congrArg Arch.pc re
      change z.pc=u.pc at pc
      have advance : z.pc=y.pc+4 := progress a y ea d
      have changed : y.pc+4#64 ≠ y.pc := by
        intro e
        exact (by decide : 4#64≠0#64) ((BitVec.add_right_inj y.pc).mp (e.trans (BitVec.add_zero y.pc).symm))
      rw [advance,out] at pc
      by_cases ex : y.mem.canExec y.pc 4=true
      · rw [ite_eq_left ⟨align,ex⟩] at pc
        by_cases sp : checkRegSPAligned y (Reg.fromSPBits n)=true
        · rw [ite_eq_left sp] at pc
          by_cases data : Unscaled.allowed (code a) y (address (dm y) n i)=true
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

def agree [VmMeta Meta] (k : Kind) (n : BitVec 5) (i : BitVec 9) (y : CpuState O Meta) :=
  if unsupported k then y.status≠.Running
  else if y.pc.toNat%4=0 then y.status=.Running ∧ y.mem.canExec y.pc 4=true ∧ ready (dm y) n ∧
    Unscaled.allowed k y (address (dm y) n i)=true else y.status≠.Running

theorem original_shared [VmMeta Meta] (a : Shared) (R : State → State → Prop) (org : originals R) (p : CpuProgram O Meta)
    (s : State) (y : CpuState O Meta) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (rel : Related s y)
    (img : bytesAt s.arch (word (code a) n i d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    agree (code a) n i y := by
  have eqn (t : State) : R s t ↔ rowStep s t :=
    ((exact_original ..).mp (org.1 a) n i d s t img).trans ((exact_original ..).mp (all_roots.1 a) n i d s t img).symm
  have supp : ¬unsupported (code a) := by cases a <;> simp [unsupported,isOutside,code]
  simp only [agree,ite_eq_right supp,eqn]
  have arch : dm y=s.arch := rel.symm
  rw [arch]
  exact comparison_iff a n i d p s y rel img

theorem original_outside [VmMeta Meta] (R : State → State → Prop) (org : originals R) (p : CpuProgram O Meta)
    (s : State) (y : CpuState O Meta) (w b : Bool) (n : BitVec 5) (i : BitVec 9) (d : BitVec 5) (rel : Related s y)
    (img : bytesAt s.arch (word (.outside w b) n i d)) :
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
    agree (.outside w b) n i y := by
  have stuck (t : State) := (outside_iff R).mp org.2 _ s t ⟨(outside_word (.outside w b) n i d).mpr rfl,img⟩
  have step (u : CpuState O Meta) := Unscaled.fullStep p y u (.outside w b) n i d ((fetched_bytes ..).mpr (rel ▸ img))
  change _ ↔ y.status≠.Running
  constructor
  · intro bi run
    obtain ⟨t,nt,_⟩ := bi.2 _ ((step _).mpr ⟨run,rfl⟩)
    exact stuck t nt
  · intro stop
    exact ⟨fun t ht => False.elim (stuck t ht),fun u hu => False.elim (stop ((step u).mp hu).1)⟩

theorem comparison [VmMeta Meta] (R : State → State → Prop) (org : originals R) (p : CpuProgram O Meta) (s : State)
    (y : CpuState O Meta) (rel : Related s y) (area : Unscaled.domain (fetchWord s.arch)) :
    let r := fetchWord s.arch
    ((∀ t, R s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, R s t ∧ Related t u)) ↔
      agree (kind r) (r.extractLsb' 5 5) (r.extractLsb' 12 9) y := by
  have img := (fetchWord_iff ..).mp ((Unscaled.complete ..).mp area)
  dsimp only
  cases k : kind (fetchWord s.arch) with
  | narrow h sg b => exact original_shared (.narrow h sg b) R org p s y _ _ _ rel (k ▸ img)
  | wide w b => exact original_shared (.wide w b) R org p s y _ _ _ rel (k ▸ img)
  | outside w b => exact original_outside R org p s y w b _ _ _ rel (k ▸ img)

theorem fetched_comparison [VmMeta Meta] (p : CpuProgram O Meta) (s : State) (y : CpuState O Meta) (rel : Related s y)
    (area : Unscaled.domain (fetchWord s.arch)) :
    let r := fetchWord s.arch
    ((∀ t, rowStep s t → ∃ u, Step p y u ∧ Related t u) ∧ (∀ u, Step p y u → ∃ t, rowStep s t ∧ Related t u)) ↔
      agree (kind r) (r.extractLsb' 5 5) (r.extractLsb' 12 9) y :=
  comparison rowStep all_roots p s y rel area

#print axioms all_roots
#print axioms original_shared
#print axioms original_outside
#print axioms comparison
#print axioms fetched_comparison
end HOLBridge.Physical.UnscaledRow
